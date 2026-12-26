//! Built-in reference/adversarial NDJSON stdio worker (`mneme worker-mock`).

use crate::blob::BlobStore;
use crate::ir::{AttemptId, Val};
use crate::worker::proto::{MAX_NDJSON_LINE_BYTES, WorkerError, WorkerMessage};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::OpenOptions;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::time::Duration;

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

