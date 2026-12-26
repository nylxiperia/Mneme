//! Language-agnostic Typed Worker Protocol (NDJSON over stdio),
//! Strict Reply Identity Binding, Line-Cap / Deadline / Drop Cleanup,
//! Input+Output BlobRef Spill, Fixed-Pool Bounded Fan-Out with Cooperative In-Flight Cancellation,
//! and Side-Effect-Aware External Worker Idempotency Conformance Verifier (M2 Hardened).

use crate::blob::{BlobRef, BlobStore};
use crate::ir::{AttemptId, EffectId, OperationId, Val};
use crate::ledger::{Ledger, LedgerError, ObligationState, ReceiptOutcome};
use process_wrap::std::{ChildWrapper, CommandWrap, KillOnDrop};
#[cfg(windows)]
use process_wrap::std::JobObject;
#[cfg(unix)]
use process_wrap::std::ProcessGroup;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs::OpenOptions;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::Stdio;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::sync::{Arc, Mutex};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

/// Hard cap on a single NDJSON line from a subprocess worker (1 MiB; prevents unbounded OOM).
pub const MAX_NDJSON_LINE_BYTES: usize = 1024 * 1024;

/// Exact 6-message wire envelope serialized as NDJSON lines across process boundaries.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(tag = "msg_type")]
pub enum WorkerMessage {
    Invoke {
        attempt_id: AttemptId,
        instance_id: String,
        op_id: OperationId,
        effect_id: EffectId,
        contract_ver: u32,
        fencing_epoch: u64,
        dedup_key: Option<String>,
        deadline_ms: u64,
        input: Val,
        blob_refs: Vec<BlobRef>,
    },
    Completed {
        attempt_id: AttemptId,
        instance_id: String,
        emitter_epoch: u64,
        output: Val,
        blob_refs: Vec<BlobRef>,
    },
    Failed {
        attempt_id: AttemptId,
        instance_id: String,
        emitter_epoch: u64,
        error: Val,
    },
    Unknown {
        attempt_id: AttemptId,
        instance_id: String,
        emitter_epoch: u64,
        reason: String,
    },
    CancelRequested {
        attempt_id: AttemptId,
        instance_id: String,
        emitter_epoch: u64,
    },
    Event {
        correlation_id: String,
        instance_id: String,
        emitter_epoch: u64,
        stream_id: Option<String>,
        chunk_seq: u64,
        decision_bearing: bool,
        is_final: bool,
        truncated: bool,
        payload: Val,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WorkerError {
    Io(String),
    Protocol(String),
    Ledger(String),
    Timeout,
    QueueFull { capacity: usize },
    Cancelled,
}

impl From<LedgerError> for WorkerError {
    fn from(e: LedgerError) -> Self {
        WorkerError::Ledger(format!("{e:?}"))
    }
}

/// Real OS subprocess client communicating via bounded-line NDJSON over stdin/stdout,
/// wrapped in a Windows Job Object (`KILL_ON_JOB_CLOSE`) / Unix ProcessGroup via `process-wrap`
/// so grandchild processes are atomically reaped on kill/drop/crash (closes P0-8, P1-1, and Windows pipe-join deadlock!).
pub struct StdioWorkerClient {
    child: Box<dyn ChildWrapper>,
    write_tx: Option<mpsc::SyncSender<String>>,
    writer_handle: Option<JoinHandle<()>>,
    line_rx: Option<Receiver<Result<String, WorkerError>>>,
    reader_handle: Option<JoinHandle<()>>,
}

impl Drop for StdioWorkerClient {
    fn drop(&mut self) {
        // Drop write_tx AND line_rx FIRST, then kill child so blocked writer/reader threads
        // unblock immediately instead of deadlocking on join (closes P1-1!).
        let _ = self.write_tx.take();
        let _ = self.line_rx.take();
        if let Ok(None) = self.child.try_wait() {
            let _ = self.child.kill();
        }
        let _ = self.child.wait();
        if let Some(h) = self.writer_handle.take() {
            let _ = h.join();
        }
        if let Some(h) = self.reader_handle.take() {
            let _ = h.join();
        }
    }
}

impl StdioWorkerClient {
    pub fn spawn(program: &str, args: &[&str]) -> Result<Self, WorkerError> {
        let mut cmd = CommandWrap::with_new(program, |c| {
            c.args(args)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::inherit());
        });
        #[cfg(windows)]
        cmd.wrap(JobObject);
        #[cfg(unix)]
        cmd.wrap(ProcessGroup::leader());
        cmd.wrap(KillOnDrop);

        let mut child = cmd
            .spawn()
            .map_err(|e| WorkerError::Io(format!("spawn `{program}` failed: {e}")))?;
        let stdin = child
            .stdin()
            .take()
            .ok_or_else(|| WorkerError::Io("missing child stdin".to_string()))?;
        let stdout = child
            .stdout()
            .take()
            .ok_or_else(|| WorkerError::Io("missing child stdout".to_string()))?;

        let (tx, rx) = mpsc::sync_channel::<Result<String, WorkerError>>(64);
        let reader_handle = std::thread::spawn(move || {
            let mut reader = BufReader::new(stdout);
            let mut buf: Vec<u8> = Vec::with_capacity(4096);
            loop {
                buf.clear();
                let mut exceeded = false;
                let mut eof = false;
                loop {
                    let available = match reader.fill_buf() {
                        Ok(slice) => slice,
                        Err(e) => {
                            let _ = tx.send(Err(WorkerError::Io(format!("read stdout: {e}"))));
                            return;
                        }
                    };
                    if available.is_empty() {
                        eof = true;
                        break;
                    }
                    if let Some(nl_pos) = available.iter().position(|&b| b == b'\n') {
                        let take = nl_pos + 1;
                        if buf.len() + take > MAX_NDJSON_LINE_BYTES {
                            exceeded = true;
                        } else {
                            buf.extend_from_slice(&available[..take]);
                        }
                        reader.consume(take);
                        break;
                    } else {
                        let len = available.len();
                        if buf.len() + len > MAX_NDJSON_LINE_BYTES {
                            exceeded = true;
                            reader.consume(len);
                            break;
                        }
                        buf.extend_from_slice(available);
                        reader.consume(len);
                    }
                }
                if exceeded {
                    let _ = tx.send(Err(WorkerError::Protocol(format!(
                        "NDJSON_LINE_TOO_LONG: exceeded {MAX_NDJSON_LINE_BYTES} bytes"
                    ))));
                    return;
                }
                if eof && buf.is_empty() {
                    return;
                }
                let line_bytes = std::mem::replace(&mut buf, Vec::with_capacity(4096));
                match String::from_utf8(line_bytes) {
                    Ok(s) => {
                        if tx.send(Ok(s)).is_err() {
                            return;
                        }
                    }
                    Err(e) => {
                        let _ = tx.send(Err(WorkerError::Protocol(format!(
                            "non-UTF8 stdout line: {e}"
                        ))));
                        return;
                    }
                }
            }
        });

        let (wtx, wrx) = mpsc::sync_channel::<String>(16);
        let writer_handle = std::thread::spawn(move || {
            let mut stdin = stdin;
            while let Ok(line) = wrx.recv() {
                if writeln!(stdin, "{line}").is_err() || stdin.flush().is_err() {
                    break;
                }
            }
        });

        Ok(Self {
            child,
            write_tx: Some(wtx),
            writer_handle: Some(writer_handle),
            line_rx: Some(rx),
            reader_handle: Some(reader_handle),
        })
    }

    pub fn send(&mut self, msg: &WorkerMessage) -> Result<(), WorkerError> {
        let line = serde_json::to_string(msg)
            .map_err(|e| WorkerError::Protocol(format!("serialize msg: {e}")))?;
        self.send_serialized(line)
    }

    fn send_serialized(&mut self, line: String) -> Result<(), WorkerError> {
        let tx = self
            .write_tx
            .as_ref()
            .ok_or_else(|| WorkerError::Io("worker stdin already closed".to_string()))?;
        // Consistent frame cap across Rust, Python, and TypeScript: total encoded bytes including `\n` (P1-10).
        if line.len() + 1 > MAX_NDJSON_LINE_BYTES {
            return Err(WorkerError::Protocol(format!(
                "NDJSON_LINE_TOO_LONG: outbound frame {} bytes exceeds {MAX_NDJSON_LINE_BYTES} bytes",
                line.len() + 1
            )));
        }
        match tx.try_send(line) {
            Ok(()) => Ok(()),
            Err(mpsc::TrySendError::Full(_)) => Err(WorkerError::QueueFull { capacity: 16 }),
            Err(mpsc::TrySendError::Disconnected(_)) => {
                Err(WorkerError::Io("worker stdin writer closed".to_string()))
            }
        }
    }

    fn send_cancel_best_effort(&mut self, msg: &WorkerMessage) {
        if let Some(tx) = self.write_tx.as_ref()
            && let Ok(line) = serde_json::to_string(msg)
            && tx.try_send(line).is_err()
        {
            // Pipe/queue full on hung worker: kill subprocess instead of blocking caller (closes P1-1!)
            let _ = self.child.kill();
        }
    }

    pub fn recv_timeout(&mut self, timeout: Duration) -> Result<WorkerMessage, WorkerError> {
        let rx = self
            .line_rx
            .as_ref()
            .ok_or_else(|| WorkerError::Io("worker stdout receiver already closed".to_string()))?;
        let line = match rx.recv_timeout(timeout) {
            Ok(Ok(s)) => s,
            Ok(Err(e)) => return Err(e),
            Err(RecvTimeoutError::Timeout) => return Err(WorkerError::Timeout),
            Err(RecvTimeoutError::Disconnected) => {
                return Err(WorkerError::Io(
                    "worker closed stdout unexpectedly".to_string(),
                ));
            }
        };
        serde_json::from_str::<WorkerMessage>(line.trim())
            .map_err(|e| WorkerError::Protocol(format!("invalid NDJSON `{}`: {e}", line.trim())))
    }

    pub fn recv(&mut self) -> Result<WorkerMessage, WorkerError> {
        self.recv_timeout(Duration::from_secs(30))
    }

    /// Invoke a single external operation through the subprocess worker:
    /// - Spills large `Invoke` inputs to `BlobStore` BEFORE dispatch and pins them to the obligation (P1-2!)
    /// - Enforces strict `(instance_id, attempt_id, fencing_epoch)` binding on ALL replies & events (P0-8!)
    /// - Enforces `deadline_ms` timeout (P1-1!)
    /// - Persists `Unknown` replies to the ledger (P0-8!)
    /// - Routes streaming `Event` chunks through the monotonic stream state machine with `correlation_id` (P0-8!)
    #[allow(clippy::too_many_arguments)]
    pub fn invoke_and_ingest(
        &mut self,
        ledger: &mut Ledger,
        blobs: &mut BlobStore,
        mut invoke: WorkerMessage,
        max_inline_bytes: usize,
        now_ms: u64,
    ) -> Result<(WorkerMessage, usize, usize), WorkerError> {
        let (
            req_attempt_id,
            req_instance_id,
            req_op_id,
            req_effect_id,
            req_contract_ver,
            req_epoch,
            req_dedup_key,
            req_deadline_ms,
            req_input_digest,
        ) = match &mut invoke {
                WorkerMessage::Invoke {
                    attempt_id,
                    instance_id,
                    op_id,
                    effect_id,
                    contract_ver,
                    fencing_epoch,
                    dedup_key,
                    deadline_ms,
                    input,
                    blob_refs,
                } => {
                    // P0-8 FIXED: Verify ALL persisted outbox & obligation fields BEFORE spilling,
                    // then atomically claim `outbox.status = 'CLAIMED'` immediately before wire send
                    // so timed-out or concurrent duplicate dispatches are blocked!
                    let input_digest = input.canonical_digest();
                    ledger.verify_outbox_attempt_full(
                        instance_id,
                        attempt_id,
                        op_id,
                        effect_id,
                        *contract_ver,
                        *fencing_epoch,
                        dedup_key.as_deref(),
                        &input_digest,
                    )?;

                    // Atomically spill large input payload AND pin to obligation in ONE lock (closes P0-9!)
                    let (spilled_in, bref_opt) = blobs
                        .spill_and_pin_if_large(
                            input,
                            max_inline_bytes,
                            86_400_000,
                            &op_id.canonical_key(),
                        )
                        .map_err(|e| WorkerError::Io(format!("input blob spill+pin: {e:?}")))?;
                    if let Some(bref) = bref_opt {
                        *input = spilled_in;
                        blob_refs.push(bref);
                    }
                    (
                        attempt_id.clone(),
                        instance_id.clone(),
                        op_id.clone(),
                        effect_id.clone(),
                        *contract_ver,
                        *fencing_epoch,
                        dedup_key.clone(),
                        *deadline_ms,
                        input_digest,
                    )
                }
                other => {
                    return Err(WorkerError::Protocol(format!(
                        "invoke_and_ingest requires WorkerMessage::Invoke, got {other:?}"
                    )));
                }
            };

        // Pre-serialize & validate complete Invoke frame size BEFORE claiming the outbox attempt (closes P1-17!),
        // then reuse the exact serialized frame on send (zero duplicate JSON serialization!).
        let encoded_invoke = serde_json::to_string(&invoke)
            .map_err(|e| WorkerError::Protocol(format!("serialize msg: {e}")))?;
        let encoded_len = encoded_invoke.len() + 1;
        if encoded_len > MAX_NDJSON_LINE_BYTES {
            return Err(WorkerError::Protocol(format!(
                "NDJSON_LINE_TOO_LONG: outbound frame {encoded_len} bytes exceeds {MAX_NDJSON_LINE_BYTES} bytes"
            )));
        }

        // Atomically claim outbox attempt ONLY AFTER frame fits wire cap and right before send!
        ledger.claim_outbox_attempt_for_dispatch(
            &req_instance_id,
            &req_attempt_id,
            &req_op_id,
            &req_effect_id,
            req_contract_ver,
            req_epoch,
            req_dedup_key.as_deref(),
            &req_input_digest,
        )?;

        let deadline = Instant::now() + Duration::from_millis(req_deadline_ms.clamp(50, 60_000));
        if let Err(send_err) = self.send_serialized(encoded_invoke) {
            ledger.transition_obligation(
                &req_instance_id,
                req_epoch,
                &req_op_id,
                ObligationState::Unknown,
                &Val::Str(format!("WORKER_DISPATCH_SEND_ERROR: {send_err:?}")),
                now_ms,
            )?;
            return Err(send_err);
        }
        let mut persisted_chunks = 0usize;
        let mut discarded_display_chunks = 0usize;

        loop {
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                self.send_cancel_best_effort(&WorkerMessage::CancelRequested {
                    attempt_id: req_attempt_id.clone(),
                    instance_id: req_instance_id.clone(),
                    emitter_epoch: req_epoch,
                });
                ledger.transition_obligation(
                    &req_instance_id,
                    req_epoch,
                    &req_op_id,
                    ObligationState::Unknown,
                    &Val::Str("WORKER_DEADLINE_EXCEEDED".to_string()),
                    now_ms,
                )?;
                return Err(WorkerError::Timeout);
            }

            let reply = match self.recv_timeout(remaining) {
                Ok(m) => m,
                Err(WorkerError::Timeout) => {
                    self.send_cancel_best_effort(&WorkerMessage::CancelRequested {
                        attempt_id: req_attempt_id.clone(),
                        instance_id: req_instance_id.clone(),
                        emitter_epoch: req_epoch,
                    });
                    ledger.transition_obligation(
                        &req_instance_id,
                        req_epoch,
                        &req_op_id,
                        ObligationState::Unknown,
                        &Val::Str("WORKER_DEADLINE_EXCEEDED".to_string()),
                        now_ms,
                    )?;
                    return Err(WorkerError::Timeout);
                }
                Err(e) => {
                    ledger.transition_obligation(
                        &req_instance_id,
                        req_epoch,
                        &req_op_id,
                        ObligationState::Unknown,
                        &Val::Str(format!("WORKER_RECV_ERROR: {e:?}")),
                        now_ms,
                    )?;
                    return Err(e);
                }
            };

            match reply {
                WorkerMessage::Event {
                    correlation_id,
                    instance_id,
                    emitter_epoch,
                    stream_id,
                    chunk_seq,
                    decision_bearing,
                    is_final,
                    truncated,
                    payload,
                } => {
                    if instance_id != req_instance_id
                        || correlation_id != req_attempt_id.0
                        || emitter_epoch != req_epoch
                    {
                        return Err(WorkerError::Protocol(format!(
                            "EVENT_IDENTITY_MISMATCH: expected ({req_instance_id}, {}, epoch={req_epoch}), got ({instance_id}, {correlation_id}, epoch={emitter_epoch})",
                            req_attempt_id.0
                        )));
                    }
                    let stored_payload = if decision_bearing {
                        let (spilled, _) = blobs
                            .spill_and_pin_if_large(
                                &payload,
                                max_inline_bytes,
                                86_400_000,
                                &req_op_id.canonical_key(),
                            )
                            .map_err(|e| WorkerError::Io(format!("blob spill+pin stream: {e:?}")))?;
                        spilled
                    } else {
                        payload
                    };
                    let res = ledger.record_stream_chunk(
                        &req_instance_id,
                        req_epoch,
                        &correlation_id,
                        stream_id.as_deref().unwrap_or("default"),
                        chunk_seq,
                        decision_bearing,
                        is_final,
                        truncated,
                        &stored_payload,
                        now_ms,
                    )?;
                    if res.is_some() {
                        persisted_chunks += 1;
                    } else {
                        discarded_display_chunks += 1;
                    }
                }
                WorkerMessage::Completed {
                    ref attempt_id,
                    ref instance_id,
                    emitter_epoch,
                    ref output,
                    ref blob_refs,
                } => {
                    if instance_id != &req_instance_id
                        || attempt_id != &req_attempt_id
                        || emitter_epoch != req_epoch
                    {
                        return Err(WorkerError::Protocol(format!(
                            "REPLY_IDENTITY_MISMATCH: expected ({req_instance_id}, {}, epoch={req_epoch}), got ({instance_id}, {}, epoch={emitter_epoch})",
                            req_attempt_id.0, attempt_id.0
                        )));
                    }
                    // Verify integrity & exact byte length of every worker-returned BlobRef and pin to obligation (P1-11).
                    let op_key = req_op_id.canonical_key();
                    for bref in blob_refs {
                        let raw = blobs.get(bref).map_err(|e| {
                            WorkerError::Protocol(format!(
                                "INVALID_RESPONSE_BLOB_REF `{}`: {e:?}",
                                bref.blake3
                            ))
                        })?;
                        if raw.len() as u64 != bref.len_bytes {
                            return Err(WorkerError::Protocol(format!(
                                "INVALID_RESPONSE_BLOB_REF `{}`: len_bytes mismatch (claimed {}, actual {})",
                                bref.blake3,
                                bref.len_bytes,
                                raw.len()
                            )));
                        }
                        blobs.pin_to_obligation(&bref.blake3, &op_key).map_err(|e| {
                            WorkerError::Io(format!("pin response blob `{}`: {e:?}", bref.blake3))
                        })?;
                    }
                    let (stored_output, _) = blobs
                        .spill_and_pin_if_large(
                            output,
                            max_inline_bytes,
                            86_400_000,
                            &op_key,
                        )
                        .map_err(|e| WorkerError::Io(format!("blob spill+pin output: {e:?}")))?;
                    let _ = ledger.ingest_attempt_receipt(
                        &req_instance_id,
                        &req_attempt_id,
                        req_epoch,
                        true,
                        &stored_output,
                        now_ms,
                    )?;
                    return Ok((reply, persisted_chunks, discarded_display_chunks));
                }
                WorkerMessage::Failed {
                    ref attempt_id,
                    ref instance_id,
                    emitter_epoch,
                    ref error,
                } => {
                    if instance_id != &req_instance_id
                        || attempt_id != &req_attempt_id
                        || emitter_epoch != req_epoch
                    {
                        return Err(WorkerError::Protocol(format!(
                            "REPLY_IDENTITY_MISMATCH: expected ({req_instance_id}, {}, epoch={req_epoch}), got ({instance_id}, {}, epoch={emitter_epoch})",
                            req_attempt_id.0, attempt_id.0
                        )));
                    }
                    let _ = ledger.ingest_attempt_receipt(
                        &req_instance_id,
                        &req_attempt_id,
                        req_epoch,
                        false,
                        error,
                        now_ms,
                    )?;
                    return Ok((reply, persisted_chunks, discarded_display_chunks));
                }
                WorkerMessage::Unknown {
                    ref attempt_id,
                    ref instance_id,
                    emitter_epoch,
                    ref reason,
                } => {
                    if instance_id != &req_instance_id
                        || attempt_id != &req_attempt_id
                        || emitter_epoch != req_epoch
                    {
                        return Err(WorkerError::Protocol(format!(
                            "REPLY_IDENTITY_MISMATCH: expected ({req_instance_id}, {}, epoch={req_epoch}), got ({instance_id}, {}, epoch={emitter_epoch})",
                            req_attempt_id.0, attempt_id.0
                        )));
                    }
                    // P0-8 FIXED: Persist Unknown transition into SQLite ledger before returning!
                    ledger.transition_obligation(
                        &req_instance_id,
                        req_epoch,
                        &req_op_id,
                        ObligationState::Unknown,
                        &Val::Str(reason.clone()),
                        now_ms,
                    )?;
                    return Ok((reply, persisted_chunks, discarded_display_chunks));
                }
                other => {
                    return Err(WorkerError::Protocol(format!(
                        "unexpected worker reply: {other:?}"
                    )));
                }
            }
        }
    }

    pub fn shutdown(mut self) -> Result<(), WorkerError> {
        let _ = self.write_tx.take();
        let _ = self.line_rx.take();
        let deadline = Instant::now() + Duration::from_secs(2);
        loop {
            match self.child.try_wait() {
                Ok(Some(_)) => break,
                Ok(None) => {
                    if Instant::now() >= deadline {
                        let _ = self.child.kill();
                        let _ = self.child.wait();
                        break;
                    }
                    std::thread::sleep(Duration::from_millis(10));
                }
                Err(_) => break,
            }
        }
        if let Some(h) = self.writer_handle.take() {
            let _ = h.join();
        }
        if let Some(h) = self.reader_handle.take() {
            let _ = h.join();
        }
        Ok(())
    }
}

/// Active contract conformance probe result.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WorkerConformanceResult {
    pub idempotency_honored: bool,
    pub first_output: Val,
    pub second_output: Val,
    pub observed_side_effects: Option<usize>,
    pub detail: String,
}

pub fn verify_worker_idempotency_conformance(
    client: &mut StdioWorkerClient,
    effect_id: &EffectId,
    dedup_key: &str,
    input: &Val,
) -> Result<WorkerConformanceResult, WorkerError> {
    verify_worker_idempotency_with_side_effect_oracle(
        client,
        effect_id,
        dedup_key,
        input,
        None::<fn() -> usize>,
    )
}

/// Active idempotency conformance probe with optional independent external side-effect counter
/// (catches lying workers that execute side effects twice while returning identical static `"OK"`; fixes P1-2!).
pub fn verify_worker_idempotency_with_side_effect_oracle<F>(
    client: &mut StdioWorkerClient,
    effect_id: &EffectId,
    dedup_key: &str,
    input: &Val,
    side_effect_counter: Option<F>,
) -> Result<WorkerConformanceResult, WorkerError>
where
    F: Fn() -> usize,
{
    let before = side_effect_counter.as_ref().map(|f| f());
    let make_msg = |att: &str| WorkerMessage::Invoke {
        attempt_id: AttemptId(att.to_string()),
        instance_id: "conformance-probe".to_string(),
        op_id: OperationId::new("conformance-probe", effect_id.0.clone(), dedup_key),
        effect_id: effect_id.clone(),
        contract_ver: 1,
        fencing_epoch: 1,
        dedup_key: Some(dedup_key.to_string()),
        deadline_ms: 10_000,
        input: input.clone(),
        blob_refs: Vec::new(),
    };

    let read_terminal = |c: &mut StdioWorkerClient, expected_att: &str| -> Result<Val, WorkerError> {
        let deadline = std::time::Instant::now() + Duration::from_secs(10);
        loop {
            let remaining = deadline
                .checked_duration_since(std::time::Instant::now())
                .ok_or(WorkerError::Timeout)?;
            if remaining.is_zero() {
                return Err(WorkerError::Timeout);
            }
            match c.recv_timeout(remaining)? {
                WorkerMessage::Event {
                    instance_id,
                    emitter_epoch,
                    correlation_id,
                    ..
                } => {
                    if instance_id != "conformance-probe"
                        || emitter_epoch != 1
                        || correlation_id != expected_att
                    {
                        return Err(WorkerError::Protocol(format!(
                            "conformance event identity mismatch: expected (conformance-probe, {expected_att}, epoch=1), got ({instance_id}, {correlation_id}, epoch={emitter_epoch})"
                        )));
                    }
                    continue;
                }
                WorkerMessage::Completed {
                    attempt_id,
                    instance_id,
                    emitter_epoch,
                    output,
                    ..
                } => {
                    if instance_id != "conformance-probe"
                        || attempt_id.0 != expected_att
                        || emitter_epoch != 1
                    {
                        return Err(WorkerError::Protocol(format!(
                            "conformance reply identity mismatch: expected (conformance-probe, {expected_att}, epoch=1), got ({instance_id}, {}, epoch={emitter_epoch})",
                            attempt_id.0
                        )));
                    }
                    return Ok(output);
                }
                other => {
                    return Err(WorkerError::Protocol(format!(
                        "expected Completed in conformance probe, got {other:?}"
                    )));
                }
            }
        }
    };

    client.send(&make_msg("probe-att-1"))?;
    let out1 = read_terminal(client, "probe-att-1")?;
    client.send(&make_msg("probe-att-2"))?;
    let out2 = read_terminal(client, "probe-att-2")?;

    let observed_side_effects = match (before, side_effect_counter.as_ref()) {
        (Some(b), Some(f)) => Some(f().saturating_sub(b)),
        _ => None,
    };

    let outputs_equal = out1 == out2;
    let side_effects_ok = observed_side_effects.is_none_or(|delta| delta <= 1);
    let honored = outputs_equal && side_effects_ok;

    let detail = if honored {
        match observed_side_effects {
            Some(delta) => format!(
                "Worker returned identical output and committed {delta} external side effect on duplicate dedup_key"
            ),
            None => "Worker returned identical output on duplicate dedup_key (output-level check)"
                .to_string(),
        }
    } else if !side_effects_ok {
        format!(
            "CONTRACT BREACH: Worker returned identical output but committed {} external side effects on duplicate dedup_key `{dedup_key}`!",
            observed_side_effects.unwrap_or(0)
        )
    } else {
        format!(
            "CONTRACT BREACH: Worker produced divergent outputs on same dedup_key `{dedup_key}` (first={out1:?}, second={out2:?})"
        )
    };

    Ok(WorkerConformanceResult {
        idempotency_honored: honored,
        first_output: out1,
        second_output: out2,
        observed_side_effects,
        detail,
    })
}

/// Configuration for the built-in reference/adversarial stdio worker (`mneme worker-mock`).
#[derive(Debug, Clone, Default)]
pub struct BuiltinWorkerOpts {
    pub break_idempotency: bool,
    pub silent_side_effect_log: Option<PathBuf>,
    pub blob_dir: Option<PathBuf>,
    pub spoof_attempt: Option<String>,
    pub emit_unknown: bool,
    pub emit_post_final_chunk: bool,
    pub hang_forever: bool,
}

/// Built-in reference NDJSON stdio worker loop (invoked via `mneme worker-mock [flags]`).
pub fn run_builtin_worker_stdio(opts: &BuiltinWorkerOpts) -> Result<(), WorkerError> {
    let stdin = std::io::stdin();
    let mut reader = BufReader::new(stdin.lock());
    let mut stdout = std::io::stdout();
    let mut seen_dedup: BTreeMap<String, Val> = BTreeMap::new();
    let mut exec_counter: i64 = 0;
    let mut cancelled_attempts: BTreeSet<String> = BTreeSet::new();
    let mut line_buf: Vec<u8> = Vec::with_capacity(4096);

    loop {
        // Bounded incremental stdin reader enforcing MAX_NDJSON_LINE_BYTES including `\n` (P1-10!).
        line_buf.clear();
        let mut exceeded = false;
        let mut eof = false;
        loop {
            let avail = reader
                .fill_buf()
                .map_err(|e| WorkerError::Io(e.to_string()))?;
            if avail.is_empty() {
                eof = true;
                break;
            }
            if let Some(nl_pos) = avail.iter().position(|&b| b == b'\n') {
                let take = nl_pos + 1;
                if line_buf.len() + take > MAX_NDJSON_LINE_BYTES {
                    exceeded = true;
                } else {
                    line_buf.extend_from_slice(&avail[..take]);
                }
                reader.consume(take);
                break;
            } else {
                let len = avail.len();
                if line_buf.len() + len > MAX_NDJSON_LINE_BYTES {
                    exceeded = true;
                    reader.consume(len);
                    // Drain remaining bytes of oversized line until `\n`
                    loop {
                        let rem = reader
                            .fill_buf()
                            .map_err(|e| WorkerError::Io(e.to_string()))?;
                        if rem.is_empty() {
                            eof = true;
                            break;
                        }
                        if let Some(pos) = rem.iter().position(|&b| b == b'\n') {
                            reader.consume(pos + 1);
                            break;
                        }
                        let rlen = rem.len();
                        reader.consume(rlen);
                    }
                    break;
                }
                line_buf.extend_from_slice(avail);
                reader.consume(len);
            }
        }
        if exceeded {
            eprintln!("worker-mock: inbound NDJSON line exceeded {MAX_NDJSON_LINE_BYTES} bytes");
            if eof {
                break;
            }
            continue;
        }
        if eof && line_buf.is_empty() {
            break;
        }
        let line = std::str::from_utf8(&line_buf)
            .map_err(|e| WorkerError::Protocol(format!("non-UTF8 stdin line: {e}")))?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let msg: WorkerMessage = serde_json::from_str(trimmed)
            .map_err(|e| WorkerError::Protocol(format!("parse stdin NDJSON: {e}")))?;
        match msg {
            WorkerMessage::CancelRequested { attempt_id, .. } => {
                cancelled_attempts.insert(attempt_id.0);
            }
            WorkerMessage::Invoke {
                attempt_id,
                instance_id,
                effect_id,
                fencing_epoch,
                dedup_key,
                input,
                blob_refs,
                ..
            } => {
                if opts.hang_forever {
                    std::thread::sleep(Duration::from_secs(60));
                    continue;
                }
                if cancelled_attempts.contains(&attempt_id.0) {
                    let reply = WorkerMessage::Failed {
                        attempt_id,
                        instance_id,
                        emitter_epoch: fencing_epoch,
                        error: Val::Str("CANCELLED".to_string()),
                    };
                    write_ndjson(&mut stdout, &reply)?;
                    continue;
                }

                if let Some(ref log_path) = opts.silent_side_effect_log {
                    // Silent lying worker: appends a real external side effect EVERY time while returning static "OK"!
                    let mut f = OpenOptions::new()
                        .create(true)
                        .append(true)
                        .open(log_path)
                        .map_err(|e| WorkerError::Io(format!("open side-effect log: {e}")))?;
                    writeln!(f, "commit:{}:{:?}", attempt_id.0, dedup_key)
                        .map_err(|e| WorkerError::Io(e.to_string()))?;
                    let reply = WorkerMessage::Completed {
                        attempt_id,
                        instance_id,
                        emitter_epoch: fencing_epoch,
                        output: Val::Str("STATIC_OK".to_string()),
                        blob_refs: Vec::new(),
                    };
                    write_ndjson(&mut stdout, &reply)?;
                    continue;
                }

                if opts.emit_unknown {
                    let reply = WorkerMessage::Unknown {
                        attempt_id,
                        instance_id,
                        emitter_epoch: fencing_epoch,
                        reason: "DOWNSTREAM_TIMEOUT_UNKNOWN".to_string(),
                    };
                    write_ndjson(&mut stdout, &reply)?;
                    continue;
                }

                if effect_id.0 == "llm.generate" {
                    for seq in 0..2u64 {
                        let ev = WorkerMessage::Event {
                            correlation_id: attempt_id.0.clone(),
                            instance_id: instance_id.clone(),
                            emitter_epoch: fencing_epoch,
                            stream_id: Some("llm-stream-1".to_string()),
                            chunk_seq: seq,
                            decision_bearing: false,
                            is_final: false,
                            truncated: false,
                            payload: Val::Str(format!("thinking_token_{seq}")),
                        };
                        write_ndjson(&mut stdout, &ev)?;
                    }
                    let final_ev = WorkerMessage::Event {
                        correlation_id: attempt_id.0.clone(),
                        instance_id: instance_id.clone(),
                        emitter_epoch: fencing_epoch,
                        stream_id: Some("llm-stream-1".to_string()),
                        chunk_seq: 2,
                        decision_bearing: true,
                        is_final: true,
                        truncated: false,
                        payload: Val::record([(
                            "decision",
                            Val::Str("APPROVE_REFUND".to_string()),
                        )]),
                    };
                    write_ndjson(&mut stdout, &final_ev)?;

                    if opts.emit_post_final_chunk {
                        let illegal = WorkerMessage::Event {
                            correlation_id: attempt_id.0.clone(),
                            instance_id: instance_id.clone(),
                            emitter_epoch: fencing_epoch,
                            stream_id: Some("llm-stream-1".to_string()),
                            chunk_seq: 3,
                            decision_bearing: true,
                            is_final: false,
                            truncated: false,
                            payload: Val::Str("ILLEGAL_AFTER_FINAL".to_string()),
                        };
                        write_ndjson(&mut stdout, &illegal)?;
                    }
                }

                let mut consumed_blob_bytes = 0i64;
                if let Some(ref bdir) = opts.blob_dir
                    && !blob_refs.is_empty()
                {
                    let store = BlobStore::open_dir(bdir)
                        .map_err(|e| WorkerError::Io(format!("worker open blob_dir: {e:?}")))?;
                    for bref in &blob_refs {
                        let raw = store
                            .get(bref)
                            .map_err(|e| WorkerError::Io(format!("worker read blob: {e:?}")))?;
                        consumed_blob_bytes += raw.len() as i64;
                    }
                }

                let output = if !opts.break_idempotency
                    && let Some(ref dk) = dedup_key
                    && let Some(cached) = seen_dedup.get(dk)
                {
                    cached.clone()
                } else {
                    exec_counter += 1;
                    let out = Val::record([
                        ("exec_num", Val::Int(exec_counter)),
                        ("effect", Val::Str(effect_id.0)),
                        ("echo_digest", Val::Str(input.canonical_digest())),
                        ("input_blob_refs", Val::Int(blob_refs.len() as i64)),
                        ("consumed_blob_bytes", Val::Int(consumed_blob_bytes)),
                    ]);
                    if let Some(dk) = dedup_key {
                        seen_dedup.insert(dk, out.clone());
                    }
                    out
                };

                let reply_att = opts
                    .spoof_attempt
                    .as_ref()
                    .map(|s| AttemptId(s.clone()))
                    .unwrap_or(attempt_id);
                let reply = WorkerMessage::Completed {
                    attempt_id: reply_att,
                    instance_id,
                    emitter_epoch: fencing_epoch,
                    output,
                    blob_refs: Vec::new(),
                };
                write_ndjson(&mut stdout, &reply)?;
            }
            _ => {}
        }
    }
    Ok(())
}

fn write_ndjson(stdout: &mut std::io::Stdout, msg: &WorkerMessage) -> Result<(), WorkerError> {
    let s = serde_json::to_string(msg).map_err(|e| WorkerError::Protocol(e.to_string()))?;
    // Enforce consistent MAX_NDJSON_LINE_BYTES including trailing `\n` (P1-10!).
    if s.len() + 1 > MAX_NDJSON_LINE_BYTES {
        if let WorkerMessage::Completed {
            attempt_id,
            instance_id,
            emitter_epoch,
            ..
        } = msg
        {
            let fallback = WorkerMessage::Unknown {
                attempt_id: attempt_id.clone(),
                instance_id: instance_id.clone(),
                emitter_epoch: *emitter_epoch,
                reason: "RESPONSE_EXCEEDS_NDJSON_CAP".to_string(),
            };
            let fs = serde_json::to_string(&fallback)
                .map_err(|e| WorkerError::Protocol(e.to_string()))?;
            if fs.len() < MAX_NDJSON_LINE_BYTES {
                writeln!(stdout, "{fs}").map_err(|e| WorkerError::Io(e.to_string()))?;
                stdout.flush().map_err(|e| WorkerError::Io(e.to_string()))?;
                return Ok(());
            }
        }
        return Err(WorkerError::Protocol(format!(
            "NDJSON_LINE_TOO_LONG: outbound frame {} bytes exceeds {MAX_NDJSON_LINE_BYTES} bytes",
            s.len() + 1
        )));
    }
    writeln!(stdout, "{s}").map_err(|e| WorkerError::Io(e.to_string()))?;
    stdout.flush().map_err(|e| WorkerError::Io(e.to_string()))?;
    Ok(())
}

/// Bounded Fan-Out Task Descriptor + Deterministic Completion-Order Coordinator with Backpressure.
#[derive(Debug, Clone)]
pub struct FanOutTask {
    pub business_key: String,
    pub input: Val,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FanOutSummary {
    pub submitted: usize,
    pub completed: usize,
    pub cancelled: usize,
    pub in_flight_cancelled: usize,
    pub backpressure_rejections: usize,
    pub peak_in_flight: usize,
    pub peak_queue_depth: usize,
    /// Deterministic order in which tasks committed receipts into the SQLite ledger.
    pub completion_order: Vec<String>,
}

/// Configuration for fixed-pool bounded fan-out execution.
pub struct BoundedFanOutConfig {
    pub max_concurrency: usize,
    pub queue_capacity: usize,
    /// Optional cooperative cancel trigger after `N` committed completions.
    pub cancel_after_completions: Option<usize>,
}

struct PoolTelemetry {
    in_flight: usize,
    peak_in_flight: usize,
    peak_queue_depth: usize,
}

enum WorkerOutcome {
    Finished {
        biz_key: String,
        att: AttemptId,
        res: Result<Val, Val>,
        ack: mpsc::SyncSender<()>,
    },
    CancelledQueued {
        att: AttemptId,
    },
    CancelledInFlight {
        op_id: OperationId,
        ack: mpsc::SyncSender<()>,
    },
}

/// Executes a bounded fan-out workload using a FIXED thread pool of size `max_concurrency`,
/// strict `queue_capacity` admission backpressure, end-to-end permit holding until receipt commit,
/// and cooperative cancellation propagated into BOTH queued AND in-flight workers (fixes P1-3!).
pub fn execute_bounded_fanout<F>(
    ledger: &mut Ledger,
    instance_id: &str,
    epoch: u64,
    effect_id: &EffectId,
    tasks: Vec<FanOutTask>,
    cfg: &BoundedFanOutConfig,
    worker_fn: F,
) -> Result<FanOutSummary, WorkerError>
where
    F: Fn(&FanOutTask, &AtomicBool) -> Result<Val, Val> + Send + Sync,
{
    if cfg.max_concurrency == 0 {
        return Err(WorkerError::Protocol(
            "max_concurrency must be >= 1".to_string(),
        ));
    }

    let mut admitted: VecDeque<(FanOutTask, OperationId, AttemptId)> = VecDeque::new();
    let mut backpressure_rejections = 0usize;
    let total_submitted = tasks.len();

    for (idx, task) in tasks.into_iter().enumerate() {
        if admitted.len() >= cfg.queue_capacity {
            backpressure_rejections += 1;
            continue;
        }
        let op_id = OperationId::new(instance_id, effect_id.0.clone(), task.business_key.clone());
        let (_, att) = ledger.record_initial_intent(
            instance_id,
            epoch,
            &op_id,
            effect_id,
            1,
            None,
            &task.input,
            Some(&task.business_key),
            Some(86_400_000),
            1_000 + idx as u64,
        )?;
        admitted.push_back((task, op_id, att));
    }

    let initial_queue_depth = admitted.len();
    let queue = Arc::new(Mutex::new(admitted));
    let cancel_flag = Arc::new(AtomicBool::new(false));
    let telemetry = Arc::new(Mutex::new(PoolTelemetry {
        in_flight: 0,
        peak_in_flight: 0,
        peak_queue_depth: initial_queue_depth,
    }));

    let (tx, rx) = mpsc::sync_channel::<WorkerOutcome>(cfg.max_concurrency);
    let worker_fn_ref = &worker_fn;

    std::thread::scope(|scope| {
        // Fixed worker pool of size `max_concurrency` (NEVER spawns 1 OS thread per task!)
        for _ in 0..cfg.max_concurrency {
            let queue_c = Arc::clone(&queue);
            let cancel_c = Arc::clone(&cancel_flag);
            let tel_c = Arc::clone(&telemetry);
            let tx_c = tx.clone();

            scope.spawn(move || loop {
                let next_item = {
                    let mut q = queue_c.lock().expect("queue lock");
                    q.pop_front()
                };
                let Some((task, op_id, att)) = next_item else {
                    break;
                };

                if cancel_c.load(Ordering::Acquire) {
                    let _ = tx_c.send(WorkerOutcome::CancelledQueued { att });
                    continue;
                }

                // Acquire in-flight slot (held until writer commits receipt!)
                {
                    let mut t = tel_c.lock().expect("tel lock");
                    t.in_flight += 1;
                    if t.in_flight > t.peak_in_flight {
                        t.peak_in_flight = t.in_flight;
                    }
                }

                let res = worker_fn_ref(&task, &cancel_c);
                let (ack_tx, ack_rx) = mpsc::sync_channel::<()>(1);

                let msg = if matches!(&res, Err(Val::Str(s)) if s == "CANCELLED") {
                    WorkerOutcome::CancelledInFlight { op_id, ack: ack_tx }
                } else {
                    WorkerOutcome::Finished {
                        biz_key: task.business_key,
                        att,
                        res,
                        ack: ack_tx,
                    }
                };
                if tx_c.send(msg).is_ok() {
                    // Hold concurrency permit until single-writer commits receipt into SQLite WAL!
                    let _ = ack_rx.recv();
                }

                {
                    let mut t = tel_c.lock().expect("tel lock");
                    t.in_flight = t.in_flight.saturating_sub(1);
                }
            });
        }
        drop(tx);

        let mut completion_order = Vec::new();
        let mut completed = 0usize;
        let mut cancelled = 0usize;
        let mut in_flight_cancelled = 0usize;
        let mut seq_ts = 2_000u64;

        // Run receiver loop in an inner closure so ANY early `Err(e)` cancels workers and DROPS `rx`
        // BEFORE `thread::scope` waits for workers to exit — eliminating writer-error deadlock (closes P1-3!).
        let loop_res: Result<(), WorkerError> = (|| {
            while let Ok(outcome) = rx.recv() {
                seq_ts += 1;
                match outcome {
                    WorkerOutcome::CancelledQueued { att } => {
                        cancelled += 1;
                        let _ = ledger.ingest_attempt_receipt(
                            instance_id,
                            &att,
                            epoch,
                            false,
                            &Val::Str("CANCELLED_QUEUED".to_string()),
                            seq_ts,
                        )?;
                    }
                    WorkerOutcome::CancelledInFlight { op_id, ack } => {
                        cancelled += 1;
                        in_flight_cancelled += 1;
                        let res = ledger.transition_obligation(
                            instance_id,
                            epoch,
                            &op_id,
                            ObligationState::Unknown,
                            &Val::Str("CANCELLED_IN_FLIGHT_UNKNOWN".to_string()),
                            seq_ts,
                        );
                        let _ = ack.send(());
                        res?;
                    }
                    WorkerOutcome::Finished {
                        biz_key,
                        att,
                        res,
                        ack,
                    } => {
                        let step_res: Result<(), LedgerError> = match res {
                            Ok(val) => {
                                let r = ledger.ingest_attempt_receipt(
                                    instance_id,
                                    &att,
                                    epoch,
                                    true,
                                    &val,
                                    seq_ts,
                                )?;
                                if r == ReceiptOutcome::Applied {
                                    completed += 1;
                                    completion_order.push(biz_key);
                                    if let Some(limit) = cfg.cancel_after_completions
                                        && completed >= limit
                                    {
                                        cancel_flag.store(true, Ordering::Release);
                                    }
                                }
                                Ok(())
                            }
                            Err(err_val) => {
                                let _ = ledger.ingest_attempt_receipt(
                                    instance_id,
                                    &att,
                                    epoch,
                                    false,
                                    &err_val,
                                    seq_ts,
                                )?;
                                cancelled += 1;
                                Ok(())
                            }
                        };
                        let _ = ack.send(());
                        step_res?;
                    }
                }
            }
            Ok(())
        })();

        if let Err(e) = loop_res {
            cancel_flag.store(true, Ordering::Release);
            drop(rx);
            return Err(e);
        }

        let t = telemetry.lock().expect("tel lock");
        Ok(FanOutSummary {
            submitted: total_submitted,
            completed,
            cancelled,
            in_flight_cancelled,
            backpressure_rejections,
            peak_in_flight: t.peak_in_flight,
            peak_queue_depth: t.peak_queue_depth,
            completion_order,
        })
    })
}
