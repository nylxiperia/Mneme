//! Process-isolated NDJSON stdio worker client (`StdioWorkerClient`) and
//! side-effect-aware idempotency conformance verifier.

use crate::blob::BlobStore;
use crate::ir::{AttemptId, EffectId, OperationId, Val};
use crate::ledger::{Ledger, ObligationState};
use crate::worker::proto::{MAX_NDJSON_LINE_BYTES, WorkerError, WorkerMessage};
use process_wrap::std::{ChildWrapper, CommandWrap, KillOnDrop};
#[cfg(windows)]
use process_wrap::std::JobObject;
#[cfg(unix)]
use process_wrap::std::ProcessGroup;
use serde::{Deserialize, Serialize};
use std::io::{BufRead, BufReader, Write};
use std::process::Stdio;
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

struct NotifyOnDrop(mpsc::SyncSender<()>);

impl Drop for NotifyOnDrop {
    fn drop(&mut self) {
        let _ = self.0.try_send(());
    }
}

/// Real OS subprocess client communicating via bounded-line NDJSON over stdin/stdout,
/// wrapped in a Windows Job Object (`KILL_ON_JOB_CLOSE`) / Unix ProcessGroup via `process-wrap`
/// so grandchild processes are atomically reaped on kill/drop/crash (closes P0-8, P1-1, and Windows pipe-join deadlock!).
pub struct StdioWorkerClient {
    child: Box<dyn ChildWrapper>,
    write_tx: Option<mpsc::SyncSender<String>>,
    writer_handle: Option<JoinHandle<()>>,
    writer_done: Option<Receiver<()>>,
    line_rx: Option<Receiver<Result<String, WorkerError>>>,
    reader_handle: Option<JoinHandle<()>>,
    reader_done: Option<Receiver<()>>,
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
        let (rd_done_tx, rd_done_rx) = mpsc::sync_channel::<()>(1);
        let reader_handle = std::thread::spawn(move || {
            let _notify = NotifyOnDrop(rd_done_tx);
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
        let (wr_done_tx, wr_done_rx) = mpsc::sync_channel::<()>(1);
        let writer_handle = std::thread::spawn(move || {
            let _notify = NotifyOnDrop(wr_done_tx);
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
            writer_done: Some(wr_done_rx),
            line_rx: Some(rx),
            reader_handle: Some(reader_handle),
            reader_done: Some(rd_done_rx),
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

    /// Invoke a read-only (non-outbox) worker effect with bounded deadline, optional blob spill,
    /// strict reply identity checks, and response BlobRef verification.
    /// Used by both live `EffectKind::ReadOnly` execution (`mneme run`) and L4 `PreFetchQuery`
    /// execution (`mneme migrate`).
    #[allow(clippy::too_many_arguments)]
    pub fn invoke_readonly(
        &mut self,
        instance_id: &str,
        fencing_epoch: u64,
        attempt_id: AttemptId,
        op_id: &OperationId,
        effect_id: &EffectId,
        contract_ver: u32,
        deadline_ms: u64,
        input: &Val,
        blobs: &mut BlobStore,
        max_inline_bytes: usize,
    ) -> Result<WorkerMessage, WorkerError> {
        let mut wire_input = input.clone();
        let mut blob_refs = Vec::new();
        let (spilled_in, bref_opt) = blobs
            .spill_and_pin_if_large(
                &wire_input,
                max_inline_bytes,
                86_400_000,
                &op_id.canonical_key(),
            )
            .map_err(|e| WorkerError::Io(format!("readonly input blob spill+pin: {e:?}")))?;
        if let Some(bref) = bref_opt {
            wire_input = spilled_in;
            blob_refs.push(bref);
        }

        let invoke = WorkerMessage::Invoke {
            attempt_id: attempt_id.clone(),
            instance_id: instance_id.to_string(),
            op_id: op_id.clone(),
            effect_id: effect_id.clone(),
            contract_ver,
            fencing_epoch,
            dedup_key: None,
            deadline_ms,
            input: wire_input,
            blob_refs,
        };
        let encoded = serde_json::to_string(&invoke)
            .map_err(|e| WorkerError::Protocol(format!("serialize readonly invoke: {e}")))?;
        if encoded.len() + 1 > MAX_NDJSON_LINE_BYTES {
            return Err(WorkerError::Protocol(format!(
                "NDJSON_LINE_TOO_LONG: outbound frame {} bytes exceeds {MAX_NDJSON_LINE_BYTES} bytes",
                encoded.len() + 1
            )));
        }
        self.send_serialized(encoded)?;

        let deadline = Instant::now() + Duration::from_millis(deadline_ms.clamp(50, 60_000));
        loop {
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                self.send_cancel_best_effort(&WorkerMessage::CancelRequested {
                    attempt_id: attempt_id.clone(),
                    instance_id: instance_id.to_string(),
                    emitter_epoch: fencing_epoch,
                });
                return Err(WorkerError::Timeout);
            }
            let reply = match self.recv_timeout(remaining) {
                Ok(m) => m,
                Err(WorkerError::Timeout) => {
                    self.send_cancel_best_effort(&WorkerMessage::CancelRequested {
                        attempt_id: attempt_id.clone(),
                        instance_id: instance_id.to_string(),
                        emitter_epoch: fencing_epoch,
                    });
                    return Err(WorkerError::Timeout);
                }
                Err(e) => return Err(e),
            };
            match reply {
                WorkerMessage::Event {
                    correlation_id,
                    instance_id: ev_inst,
                    emitter_epoch,
                    decision_bearing,
                    ..
                } => {
                    if ev_inst != instance_id
                        || correlation_id != attempt_id.0
                        || emitter_epoch != fencing_epoch
                    {
                        return Err(WorkerError::Protocol(format!(
                            "EVENT_IDENTITY_MISMATCH: expected ({instance_id}, {}, epoch={fencing_epoch}), got ({ev_inst}, {correlation_id}, epoch={emitter_epoch})",
                            attempt_id.0
                        )));
                    }
                    if decision_bearing {
                        return Err(WorkerError::Protocol(format!(
                            "READONLY_DECISION_STREAM_UNSUPPORTED: readonly effect `{}` emitted decision_bearing stream event",
                            effect_id.0
                        )));
                    }
                }
                WorkerMessage::Completed {
                    attempt_id: ref rep_att,
                    instance_id: ref rep_inst,
                    emitter_epoch,
                    ref blob_refs,
                    ..
                } => {
                    if rep_inst != instance_id
                        || rep_att != &attempt_id
                        || emitter_epoch != fencing_epoch
                    {
                        return Err(WorkerError::Protocol(format!(
                            "REPLY_IDENTITY_MISMATCH: expected ({instance_id}, {}, epoch={fencing_epoch}), got ({rep_inst}, {}, epoch={emitter_epoch})",
                            attempt_id.0, rep_att.0
                        )));
                    }
                    let op_key = op_id.canonical_key();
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
                            WorkerError::Io(format!("pin readonly response blob `{}`: {e:?}", bref.blake3))
                        })?;
                    }
                    return Ok(reply);
                }
                WorkerMessage::Failed {
                    attempt_id: ref rep_att,
                    instance_id: ref rep_inst,
                    emitter_epoch,
                    ..
                }
                | WorkerMessage::Unknown {
                    attempt_id: ref rep_att,
                    instance_id: ref rep_inst,
                    emitter_epoch,
                    ..
                } => {
                    if rep_inst != instance_id
                        || rep_att != &attempt_id
                        || emitter_epoch != fencing_epoch
                    {
                        return Err(WorkerError::Protocol(format!(
                            "REPLY_IDENTITY_MISMATCH: expected ({instance_id}, {}, epoch={fencing_epoch}), got ({rep_inst}, {}, epoch={emitter_epoch})",
                            attempt_id.0, rep_att.0
                        )));
                    }
                    return Ok(reply);
                }
                other => {
                    return Err(WorkerError::Protocol(format!(
                        "unexpected readonly worker reply: {other:?}"
                    )));
                }
            }
        }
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

        let loop_res: Result<(WorkerMessage, usize, usize), WorkerError> = loop {
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                self.send_cancel_best_effort(&WorkerMessage::CancelRequested {
                    attempt_id: req_attempt_id.clone(),
                    instance_id: req_instance_id.clone(),
                    emitter_epoch: req_epoch,
                });
                break Err(WorkerError::Timeout);
            }

            let reply = match self.recv_timeout(remaining) {
                Ok(m) => m,
                Err(WorkerError::Timeout) => {
                    self.send_cancel_best_effort(&WorkerMessage::CancelRequested {
                        attempt_id: req_attempt_id.clone(),
                        instance_id: req_instance_id.clone(),
                        emitter_epoch: req_epoch,
                    });
                    break Err(WorkerError::Timeout);
                }
                Err(e) => break Err(e),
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
                        break Err(WorkerError::Protocol(format!(
                            "EVENT_IDENTITY_MISMATCH: expected ({req_instance_id}, {}, epoch={req_epoch}), got ({instance_id}, {correlation_id}, epoch={emitter_epoch})",
                            req_attempt_id.0
                        )));
                    }
                    let stored_payload = if decision_bearing {
                        match blobs.spill_and_pin_if_large(
                            &payload,
                            max_inline_bytes,
                            86_400_000,
                            &req_op_id.canonical_key(),
                        ) {
                            Ok((spilled, _)) => spilled,
                            Err(e) => {
                                break Err(WorkerError::Io(format!(
                                    "blob spill+pin stream: {e:?}"
                                )));
                            }
                        }
                    } else {
                        payload
                    };
                    let res = match ledger.record_stream_chunk(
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
                    ) {
                        Ok(r) => r,
                        Err(e) => break Err(WorkerError::from(e)),
                    };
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
                        break Err(WorkerError::Protocol(format!(
                            "REPLY_IDENTITY_MISMATCH: expected ({req_instance_id}, {}, epoch={req_epoch}), got ({instance_id}, {}, epoch={emitter_epoch})",
                            req_attempt_id.0, attempt_id.0
                        )));
                    }
                    // Verify integrity & exact byte length of every worker-returned BlobRef and pin to obligation (P1-11).
                    let op_key = req_op_id.canonical_key();
                    let mut bad_blob: Option<WorkerError> = None;
                    for bref in blob_refs {
                        let raw = match blobs.get(bref) {
                            Ok(r) => r,
                            Err(e) => {
                                bad_blob = Some(WorkerError::Protocol(format!(
                                    "INVALID_RESPONSE_BLOB_REF `{}`: {e:?}",
                                    bref.blake3
                                )));
                                break;
                            }
                        };
                        if raw.len() as u64 != bref.len_bytes {
                            bad_blob = Some(WorkerError::Protocol(format!(
                                "INVALID_RESPONSE_BLOB_REF `{}`: len_bytes mismatch (claimed {}, actual {})",
                                bref.blake3,
                                bref.len_bytes,
                                raw.len()
                            )));
                            break;
                        }
                        if let Err(e) = blobs.pin_to_obligation(&bref.blake3, &op_key) {
                            bad_blob = Some(WorkerError::Io(format!(
                                "pin response blob `{}`: {e:?}",
                                bref.blake3
                            )));
                            break;
                        }
                    }
                    if let Some(err) = bad_blob {
                        break Err(err);
                    }
                    let stored_output = match blobs.spill_and_pin_if_large(
                        output,
                        max_inline_bytes,
                        86_400_000,
                        &op_key,
                    ) {
                        Ok((so, _)) => so,
                        Err(e) => {
                            break Err(WorkerError::Io(format!("blob spill+pin output: {e:?}")));
                        }
                    };
                    if let Err(e) = ledger.ingest_attempt_receipt(
                        &req_instance_id,
                        &req_attempt_id,
                        req_epoch,
                        true,
                        &stored_output,
                        now_ms,
                    ) {
                        break Err(WorkerError::from(e));
                    }
                    break Ok((reply, persisted_chunks, discarded_display_chunks));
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
                        break Err(WorkerError::Protocol(format!(
                            "REPLY_IDENTITY_MISMATCH: expected ({req_instance_id}, {}, epoch={req_epoch}), got ({instance_id}, {}, epoch={emitter_epoch})",
                            req_attempt_id.0, attempt_id.0
                        )));
                    }
                    if let Err(e) = ledger.ingest_attempt_receipt(
                        &req_instance_id,
                        &req_attempt_id,
                        req_epoch,
                        false,
                        error,
                        now_ms,
                    ) {
                        break Err(WorkerError::from(e));
                    }
                    break Ok((reply, persisted_chunks, discarded_display_chunks));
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
                        break Err(WorkerError::Protocol(format!(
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
                    break Err(WorkerError::Protocol(format!(
                        "unexpected worker reply: {other:?}"
                    )));
                }
            }
        };

        // Unified post-claim error convergence (closes Round-1 & Round-2 P1-01!):
        // ANY non-terminal failure after claiming & dispatching MUST persist `ObligationState::Unknown`
        // unless the obligation is ALREADY terminal/Unknown; ALL ledger errors (including
        // `IntegerOverflow`, `FencingRejected`, `Sql`, `SnapshotConflict`) propagate WITH the original
        // worker error preserved as context!
        if let Err(err) = loop_res {
            let reason = match err {
                WorkerError::Timeout => "WORKER_DEADLINE_EXCEEDED".to_string(),
                ref other => format!("WORKER_POST_CLAIM_ERROR: {other}"),
            };
            if let Err(le) = ledger.mark_unknown_if_in_flight(
                &req_instance_id,
                req_epoch,
                &req_op_id,
                &Val::Str(reason),
                now_ms,
            ) {
                return Err(WorkerError::Ledger(format!(
                    "failed to persist Unknown after worker error ({err}): {le}"
                )));
            }
            return Err(err);
        }
        loop_res
    }

    pub fn shutdown(mut self) -> Result<(), WorkerError> {
        let _ = self.write_tx.take();
        let _ = self.line_rx.take();
        let deadline = Instant::now() + Duration::from_secs(2);
        let mut first_err: Option<WorkerError> = None;
        loop {
            match self.child.try_wait() {
                Ok(Some(_)) => break,
                Ok(None) => {
                    if Instant::now() >= deadline {
                        if let Err(e) = self.child.kill() {
                            first_err.get_or_insert_with(|| {
                                WorkerError::Io(format!("kill worker during shutdown: {e}"))
                            });
                        }
                        if let Err(e) = self.child.wait() {
                            first_err.get_or_insert_with(|| {
                                WorkerError::Io(format!("wait worker after kill: {e}"))
                            });
                        }
                        break;
                    }
                    std::thread::sleep(Duration::from_millis(10));
                }
                Err(e) => {
                    first_err.get_or_insert_with(|| {
                        WorkerError::Io(format!("try_wait worker during shutdown: {e}"))
                    });
                    break;
                }
            }
        }
        let join_bounded = |name: &str,
                            handle: Option<JoinHandle<()>>,
                            done: Option<Receiver<()>>,
                            first_err: &mut Option<WorkerError>| {
            if let Some(h) = handle {
                let exited = match done {
                    Some(rx) => {
                        let rem = deadline.saturating_duration_since(Instant::now());
                        matches!(rx.recv_timeout(rem), Ok(()) | Err(RecvTimeoutError::Disconnected))
                    }
                    None => true,
                };
                if exited {
                    if h.join().is_err() {
                        first_err.get_or_insert_with(|| {
                            WorkerError::Io(format!("worker {name} thread panicked during shutdown"))
                        });
                    }
                } else {
                    first_err.get_or_insert(WorkerError::Timeout);
                }
            }
        };
        join_bounded(
            "writer",
            self.writer_handle.take(),
            self.writer_done.take(),
            &mut first_err,
        );
        join_bounded(
            "reader",
            self.reader_handle.take(),
            self.reader_done.take(),
            &mut first_err,
        );
        match first_err {
            Some(e) => Err(e),
            None => Ok(()),
        }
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
