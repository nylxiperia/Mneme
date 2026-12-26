//! Empirical 100-Way Fan-Out SQLite WAL Benchmark (`mneme bench-wal`) — Fair Apples-to-Apples Harness.
//! Both Mode A (Serialized Single-Writer Actor) and Mode B (Direct Multi-Connection Writers) execute
//! IDENTICAL interleaved intent->work->receipt workloads across `N` worker threads, include full
//! queueing / SQLITE_BUSY retry wait in per-commit latency, sample pre-checkpoint WAL peak while
//! connections are open, run identical `PRAGMA wal_checkpoint(TRUNCATE)`, and measure cold reopen.

use crate::ir::{ArtifactId, AttemptId, EffectId, OperationId, Val};
use crate::ledger::{BatchWriteCmd, BatchWriteResult, Ledger, LedgerError};
use crate::scenarios::{cleanup_wal_files, temp_wal_path};
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Barrier, Mutex, mpsc};
use std::time::Instant;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WalModeMetrics {
    pub mode: String,
    pub fanout_tasks: usize,
    /// Logical durable operations acknowledged (intents + receipts).
    pub total_commits: usize,
    /// Actual SQLite WAL `COMMIT` transactions executed (`== total_commits` for unbatched modes,
    /// and number of committed group batches for Group Commit!).
    pub wal_tx_commits: usize,
    pub total_wall_ms: f64,
    pub throughput_commits_per_sec: f64,
    pub write_p50_ms: f64,
    pub write_p95_ms: f64,
    pub write_p99_ms: f64,
    pub write_max_ms: f64,
    pub cold_reopen_and_replay_ms: f64,
    pub pre_checkpoint_wal_only_bytes: u64,
    pub pre_checkpoint_total_bytes: u64,
    pub db_plus_wal_bytes: u64,
    pub bytes_per_commit: u64,
    pub busy_conflicts: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WalBenchmarkReport {
    pub serialized_writer: WalModeMetrics,
    pub group_commit_writer: WalModeMetrics,
    pub direct_multi_conn: WalModeMetrics,
}

fn percentile(sorted: &[f64], p: f64) -> f64 {
    if sorted.is_empty() {
        return 0.0;
    }
    let idx = ((sorted.len() as f64 - 1.0) * p).round() as usize;
    sorted[idx.min(sorted.len() - 1)]
}

fn wal_only_bytes(path: &Path) -> u64 {
    let mut wal_os = path.as_os_str().to_os_string();
    wal_os.push("-wal");
    fs::metadata(&wal_os).map(|m| m.len()).unwrap_or(0)
}

fn total_sqlite_bytes(path: &Path) -> u64 {
    let base = fs::metadata(path).map(|m| m.len()).unwrap_or(0);
    let mut wal_os = path.as_os_str().to_os_string();
    wal_os.push("-wal");
    let wal = fs::metadata(&wal_os).map(|m| m.len()).unwrap_or(0);
    let mut shm_os = path.as_os_str().to_os_string();
    shm_os.push("-shm");
    let shm = fs::metadata(&shm_os).map(|m| m.len()).unwrap_or(0);
    base + wal + shm
}

enum ActorReq {
    Intent {
        op: OperationId,
        input: Val,
        dedup_key: String,
        ts: u64,
        reply: mpsc::SyncSender<AttemptId>,
    },
    Receipt {
        att: AttemptId,
        out: Val,
        ts: u64,
        reply: mpsc::SyncSender<()>,
    },
}

/// Upper bound on fan-out benchmark workload to prevent allocation overflow panics (P1-16).
pub const MAX_BENCH_TASKS: usize = 100_000;

fn safe_latency_vec(tasks: usize) -> Vec<f64> {
    let cap = tasks
        .min(MAX_BENCH_TASKS)
        .checked_mul(2)
        .unwrap_or(MAX_BENCH_TASKS * 2);
    let mut v = Vec::new();
    let _ = v.try_reserve(cap);
    v
}

/// Mode A: `max_workers` threads running IDENTICAL interleaved intent -> work -> receipt loops,
/// funneling commits through 1 serialized SQLite WAL writer actor (latency includes full queue wait!).
pub fn bench_serialized_wal_writer(fanout_tasks: usize, max_workers: usize) -> WalModeMetrics {
    let db_path = temp_wal_path("bench_serialized");
    let eff = EffectId("fanout.work".to_string());
    let inst = "bench-inst-a";

    let mut ledger = Ledger::open_file(&db_path).expect("open wal");
    ledger
        .create_instance(inst, &ArtifactId("bench-v1".to_string()), 0)
        .expect("create inst");

    let t0 = Instant::now();
    let all_latencies = Arc::new(Mutex::new(safe_latency_vec(fanout_tasks)));
    let (tx, rx) = mpsc::sync_channel::<ActorReq>(max_workers.max(1) * 2);
    let chunk_size = fanout_tasks.div_ceil(max_workers.max(1));

    std::thread::scope(|s| {
        for t in 0..max_workers {
            let start = t * chunk_size;
            let end = (start + chunk_size).min(fanout_tasks);
            if start >= end {
                continue;
            }
            let tx_c = tx.clone();
            let eff_c = eff.clone();
            let lats_c = Arc::clone(&all_latencies);
            s.spawn(move || {
                let mut local_lats = Vec::with_capacity((end - start) * 2);
                for i in start..end {
                    let op = OperationId::new(inst, eff_c.0.clone(), format!("task_{i:03}"));
                    let input = Val::record([
                        ("task", Val::Int(i as i64)),
                        ("payload", Val::Str("x".repeat(128))),
                    ]);
                    let wt = Instant::now();
                    let (rtx, rrx) = mpsc::sync_channel(1);
                    tx_c.send(ActorReq::Intent {
                        op,
                        input,
                        dedup_key: format!("dk:{i}"),
                        ts: 1_000 + i as u64,
                        reply: rtx,
                    })
                    .expect("send intent");
                    let att = rrx.recv().expect("recv att");
                    local_lats.push(wt.elapsed().as_secs_f64() * 1000.0);

                    let out = Val::record([("done", Val::Int(i as i64))]);
                    let wt2 = Instant::now();
                    let (rtx2, rrx2) = mpsc::sync_channel(1);
                    tx_c.send(ActorReq::Receipt {
                        att,
                        out,
                        ts: 2_000 + i as u64,
                        reply: rtx2,
                    })
                    .expect("send receipt");
                    rrx2.recv().expect("recv ack");
                    local_lats.push(wt2.elapsed().as_secs_f64() * 1000.0);
                }
                lats_c.lock().expect("lats").extend(local_lats);
            });
        }
        drop(tx);

        // Single-writer actor commits every intent & receipt sequentially on one WAL connection
        while let Ok(req) = rx.recv() {
            match req {
                ActorReq::Intent {
                    op,
                    input,
                    dedup_key,
                    ts,
                    reply,
                } => {
                    let (_, att) = ledger
                        .record_initial_intent(
                            inst,
                            1,
                            &op,
                            &eff,
                            1,
                            None,
                            &input,
                            Some(&dedup_key),
                            Some(86_400_000),
                            ts,
                        )
                        .expect("intent");
                    let _ = reply.send(att);
                }
                ActorReq::Receipt {
                    att,
                    out,
                    ts,
                    reply,
                } => {
                    let _ = ledger
                        .ingest_attempt_receipt(inst, &att, 1, true, &out, ts)
                        .expect("receipt");
                    let _ = reply.send(());
                }
            }
        }
    });

    let total_wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let pre_checkpoint_wal_only_bytes = wal_only_bytes(&db_path);
    let pre_checkpoint_total_bytes = total_sqlite_bytes(&db_path);
    ledger.checkpoint_truncate().expect("checkpoint A");
    drop(ledger);
    let db_bytes = total_sqlite_bytes(&db_path);

    let rt0 = Instant::now();
    {
        let mut reopened = Ledger::open_file(&db_path).expect("reopen");
        let bundle = reopened
            .capture_verification_snapshot(inst)
            .expect("snapshot");
        assert_eq!(bundle.obligations.len(), fanout_tasks);
        assert!(bundle.events.len() >= fanout_tasks * 2);
    }
    let recovery_ms = rt0.elapsed().as_secs_f64() * 1000.0;
    cleanup_wal_files(&db_path);

    let mut latencies_ms = all_latencies.lock().expect("lats").clone();
    latencies_ms.sort_by(|a, b| a.total_cmp(b));
    let total_commits = latencies_ms.len();
    WalModeMetrics {
        mode: "serialized_single_writer_wal".to_string(),
        fanout_tasks,
        total_commits,
        wal_tx_commits: total_commits,
        total_wall_ms,
        throughput_commits_per_sec: (total_commits as f64) / (total_wall_ms / 1000.0).max(1e-6),
        write_p50_ms: percentile(&latencies_ms, 0.50),
        write_p95_ms: percentile(&latencies_ms, 0.95),
        write_p99_ms: percentile(&latencies_ms, 0.99),
        write_max_ms: latencies_ms.last().copied().unwrap_or(0.0),
        cold_reopen_and_replay_ms: recovery_ms,
        pre_checkpoint_wal_only_bytes,
        pre_checkpoint_total_bytes,
        db_plus_wal_bytes: db_bytes,
        bytes_per_commit: db_bytes / (total_commits as u64).max(1),
        busy_conflicts: 0,
    }
}

/// Mode B: Multiple OS threads holding separate SQLite WAL connections writing concurrently.
/// Includes full retry wait in latency, samples pre-checkpoint WAL size BEFORE closing connections,
/// and runs identical `PRAGMA wal_checkpoint(TRUNCATE)` before post-checkpoint size measurement.
pub fn bench_multi_conn_wal_writers(fanout_tasks: usize, num_threads: usize) -> WalModeMetrics {
    let db_path = temp_wal_path("bench_multiconn");
    let eff = EffectId("fanout.work".to_string());
    let inst = "bench-inst-b";

    {
        let mut ledger = Ledger::open_file(&db_path).expect("open wal");
        ledger
            .create_instance(inst, &ArtifactId("bench-v1".to_string()), 0)
            .expect("create inst");
    }

    let busy_conflicts = Arc::new(AtomicUsize::new(0));
    let all_latencies = Arc::new(Mutex::new(safe_latency_vec(fanout_tasks)));
    let chunk_size = fanout_tasks.div_ceil(num_threads.max(1));

    let active_threads = (0..num_threads)
        .filter(|&t| t * chunk_size < fanout_tasks)
        .count();
    let start_barrier = Arc::new(Barrier::new(active_threads + 1));
    let sample_barrier = Arc::new(Barrier::new(active_threads + 1));
    let release_barrier = Arc::new(Barrier::new(active_threads + 1));

    let (total_wall_ms, pre_checkpoint_wal_only_bytes, pre_checkpoint_total_bytes) =
        std::thread::scope(|s| {
            for t in 0..num_threads {
                let start = t * chunk_size;
                let end = (start + chunk_size).min(fanout_tasks);
                if start >= end {
                    continue;
                }
                let path_c = db_path.clone();
                let eff_c = eff.clone();
                let busy_c = Arc::clone(&busy_conflicts);
                let lats_c = Arc::clone(&all_latencies);
                let stb = Arc::clone(&start_barrier);
                let sb = Arc::clone(&sample_barrier);
                let rb = Arc::clone(&release_barrier);
                s.spawn(move || {
                    // Open connection BEFORE start_barrier so connection setup is excluded (matching Mode A; fixes P1-5!)
                    let mut conn = Ledger::open_file(&path_c).expect("thread conn");
                    let mut local_lats = Vec::with_capacity((end - start) * 2);
                    stb.wait();
                    for i in start..end {
                        let op = OperationId::new(inst, eff_c.0.clone(), format!("task_{i:03}"));
                        let input = Val::record([
                            ("task", Val::Int(i as i64)),
                            ("payload", Val::Str("x".repeat(128))),
                        ]);
                        let wt = Instant::now();
                        let att = loop {
                            match conn.record_initial_intent(
                                inst,
                                1,
                                &op,
                                &eff_c,
                                1,
                                None,
                                &input,
                                Some(&format!("dk:{i}")),
                                Some(86_400_000),
                                1_000 + i as u64,
                            ) {
                                Ok((_, att)) => {
                                    local_lats.push(wt.elapsed().as_secs_f64() * 1000.0);
                                    break att;
                                }
                                Err(LedgerError::SnapshotConflict(_)) => {
                                    busy_c.fetch_add(1, Ordering::Relaxed);
                                }
                                Err(e) => panic!("unexpected multi-conn intent error: {e:?}"),
                            }
                        };
                        let out = Val::record([("done", Val::Int(i as i64))]);
                        let wt2 = Instant::now();
                        loop {
                            match conn.ingest_attempt_receipt(
                                inst,
                                &att,
                                1,
                                true,
                                &out,
                                2_000 + i as u64,
                            ) {
                                Ok(_) => {
                                    local_lats.push(wt2.elapsed().as_secs_f64() * 1000.0);
                                    break;
                                }
                                Err(LedgerError::SnapshotConflict(_)) => {
                                    busy_c.fetch_add(1, Ordering::Relaxed);
                                }
                                Err(e) => panic!("unexpected multi-conn receipt error: {e:?}"),
                            }
                        }
                    }
                    lats_c.lock().expect("lats lock").extend(local_lats);
                    sb.wait();
                    rb.wait();
                    drop(conn);
                });
            }
            start_barrier.wait();
            let t0 = Instant::now();
            sample_barrier.wait();
            let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
            let pre_wal_only = wal_only_bytes(&db_path);
            let pre_total = total_sqlite_bytes(&db_path);
            release_barrier.wait();
            (wall_ms, pre_wal_only, pre_total)
        });
    {
        let mut ck = Ledger::open_file(&db_path).expect("open for checkpoint B");
        ck.checkpoint_truncate().expect("checkpoint B");
    }
    let db_bytes = total_sqlite_bytes(&db_path);

    let rt0 = Instant::now();
    {
        let mut reopened = Ledger::open_file(&db_path).expect("reopen");
        let bundle = reopened
            .capture_verification_snapshot(inst)
            .expect("snapshot");
        assert_eq!(bundle.obligations.len(), fanout_tasks);
        assert!(bundle.events.len() >= fanout_tasks * 2);
    }
    let recovery_ms = rt0.elapsed().as_secs_f64() * 1000.0;
    cleanup_wal_files(&db_path);

    let mut latencies_ms = all_latencies.lock().expect("lats").clone();
    latencies_ms.sort_by(|a, b| a.total_cmp(b));
    let total_commits = latencies_ms.len();
    WalModeMetrics {
        mode: format!("direct_multi_conn_wal_{num_threads}t"),
        fanout_tasks,
        total_commits,
        wal_tx_commits: total_commits,
        total_wall_ms,
        throughput_commits_per_sec: (total_commits as f64) / (total_wall_ms / 1000.0).max(1e-6),
        write_p50_ms: percentile(&latencies_ms, 0.50),
        write_p95_ms: percentile(&latencies_ms, 0.95),
        write_p99_ms: percentile(&latencies_ms, 0.99),
        write_max_ms: latencies_ms.last().copied().unwrap_or(0.0),
        cold_reopen_and_replay_ms: recovery_ms,
        pre_checkpoint_wal_only_bytes,
        pre_checkpoint_total_bytes,
        db_plus_wal_bytes: db_bytes,
        bytes_per_commit: db_bytes / (total_commits as u64).max(1),
        busy_conflicts: busy_conflicts.load(Ordering::Relaxed),
    }
}

/// Mode C (M3 PoC-2): Single-Writer Channel Group Commit over SQLite WAL (`synchronous=FULL`)
/// with per-command `SAVEPOINT` isolation and strict Commit-After-Ack!
/// Drains up to `max_batch` queued writes into ONE SQLite transaction per fsync.
pub fn bench_group_commit_wal_writer(
    fanout_tasks: usize,
    max_workers: usize,
    max_batch: usize,
) -> WalModeMetrics {
    let db_path = temp_wal_path("bench_group_commit");
    let eff = EffectId("fanout.work".to_string());
    let inst = "bench-inst-gc";

    let mut ledger = Ledger::open_file(&db_path).expect("open wal");
    ledger
        .create_instance(inst, &ArtifactId("bench-v1".to_string()), 0)
        .expect("create inst");

    let t0 = Instant::now();
    let all_latencies = Arc::new(Mutex::new(safe_latency_vec(fanout_tasks)));
    type GroupReq = (BatchWriteCmd, mpsc::SyncSender<Result<BatchWriteResult, LedgerError>>);
    let (tx, rx) = mpsc::sync_channel::<GroupReq>(max_workers.max(1) * 8);
    let chunk_size = fanout_tasks.div_ceil(max_workers.max(1));

    let wal_tx_commits = std::thread::scope(|s| {
        for t in 0..max_workers {
            let start = t * chunk_size;
            let end = (start + chunk_size).min(fanout_tasks);
            if start >= end {
                continue;
            }
            let tx_c = tx.clone();
            let eff_c = eff.clone();
            let lats_c = Arc::clone(&all_latencies);
            s.spawn(move || {
                let mut local_lats = Vec::with_capacity((end - start) * 2);
                for i in start..end {
                    let op = OperationId::new(inst, eff_c.0.clone(), format!("task_{i:04}"));
                    let input = Val::record([
                        ("task", Val::Int(i as i64)),
                        ("payload", Val::Str("x".repeat(128))),
                    ]);
                    let wt = Instant::now();
                    let (rtx, rrx) = mpsc::sync_channel(1);
                    tx_c.send((
                        BatchWriteCmd::InitialIntent {
                            instance_id: inst.to_string(),
                            emitter_epoch: 1,
                            op_id: op,
                            effect_id: eff_c.clone(),
                            contract_ver: 1,
                            parent_op_key: None,
                            input,
                            dedup_key: Some(format!("dk:{i}")),
                            dedup_expires_ms: Some(86_400_000),
                            timestamp_ms: 1_000 + i as u64,
                        },
                        rtx,
                    ))
                    .expect("send intent");
                    let att = match rrx.recv().expect("recv att").expect("intent ok") {
                        BatchWriteResult::IntentRecorded { attempt_id, .. } => attempt_id,
                        other => panic!("unexpected result {other:?}"),
                    };
                    local_lats.push(wt.elapsed().as_secs_f64() * 1000.0);

                    let out = Val::record([("done", Val::Int(i as i64))]);
                    let wt2 = Instant::now();
                    let (rtx2, rrx2) = mpsc::sync_channel(1);
                    tx_c.send((
                        BatchWriteCmd::IngestReceipt {
                            instance_id: inst.to_string(),
                            attempt_id: att,
                            emitter_epoch: 1,
                            committed: true,
                            payload: out,
                            timestamp_ms: 2_000 + i as u64,
                        },
                        rtx2,
                    ))
                    .expect("send receipt");
                    let _ = rrx2.recv().expect("recv ack").expect("receipt ok");
                    local_lats.push(wt2.elapsed().as_secs_f64() * 1000.0);
                }
                lats_c.lock().expect("lats").extend(local_lats);
            });
        }
        drop(tx);

        // Single-writer Group Commit actor: blocks for 1st item, non-blocking drains up to `max_batch`,
        // commits ALL in 1 WAL fsync with per-cmd SAVEPOINT isolation, THEN acks all callers!
        let cap = max_batch.max(1);
        let mut batch_cmds = Vec::with_capacity(cap);
        let mut batch_replies = Vec::with_capacity(cap);
        let mut wal_tx_count = 0usize;
        while let Ok((first_cmd, first_rep)) = rx.recv() {
            batch_cmds.clear();
            batch_replies.clear();
            batch_cmds.push(first_cmd);
            batch_replies.push(first_rep);
            while batch_cmds.len() < cap {
                match rx.try_recv() {
                    Ok((c, r)) => {
                        batch_cmds.push(c);
                        batch_replies.push(r);
                    }
                    Err(_) => break,
                }
            }
            let outcomes = ledger
                .apply_batch_with_savepoints(&batch_cmds)
                .expect("group commit batch");
            wal_tx_count += 1;
            for (rep, res) in batch_replies.drain(..).zip(outcomes) {
                let _ = rep.send(res);
            }
        }
        wal_tx_count
    });

    let total_wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let pre_checkpoint_wal_only_bytes = wal_only_bytes(&db_path);
    let pre_checkpoint_total_bytes = total_sqlite_bytes(&db_path);
    ledger.checkpoint_truncate().expect("checkpoint GC");
    drop(ledger);
    let db_bytes = total_sqlite_bytes(&db_path);

    let rt0 = Instant::now();
    {
        let mut reopened = Ledger::open_file(&db_path).expect("reopen");
        let bundle = reopened
            .capture_verification_snapshot(inst)
            .expect("snapshot");
        assert_eq!(bundle.obligations.len(), fanout_tasks);
        assert!(bundle.events.len() >= fanout_tasks * 2);
    }
    let recovery_ms = rt0.elapsed().as_secs_f64() * 1000.0;
    cleanup_wal_files(&db_path);

    let mut latencies_ms = all_latencies.lock().expect("lats").clone();
    latencies_ms.sort_by(|a, b| a.total_cmp(b));
    let total_commits = latencies_ms.len();
    WalModeMetrics {
        mode: format!("group_commit_wal_b{max_batch}_{max_workers}w"),
        fanout_tasks,
        total_commits,
        wal_tx_commits,
        total_wall_ms,
        throughput_commits_per_sec: (total_commits as f64) / (total_wall_ms / 1000.0).max(1e-6),
        write_p50_ms: percentile(&latencies_ms, 0.50),
        write_p95_ms: percentile(&latencies_ms, 0.95),
        write_p99_ms: percentile(&latencies_ms, 0.99),
        write_max_ms: latencies_ms.last().copied().unwrap_or(0.0),
        cold_reopen_and_replay_ms: recovery_ms,
        pre_checkpoint_wal_only_bytes,
        pre_checkpoint_total_bytes,
        db_plus_wal_bytes: db_bytes,
        bytes_per_commit: db_bytes / (total_commits as u64).max(1),
        busy_conflicts: 0,
    }
}

pub fn run_wal_fanout_benchmark(fanout_tasks: usize) -> WalBenchmarkReport {
    let fanout_tasks = fanout_tasks.clamp(1, MAX_BENCH_TASKS);
    let workers = if fanout_tasks >= 500 { 32 } else { 8 };
    WalBenchmarkReport {
        serialized_writer: bench_serialized_wal_writer(fanout_tasks, workers),
        group_commit_writer: bench_group_commit_wal_writer(fanout_tasks, workers, 64),
        direct_multi_conn: bench_multi_conn_wal_writers(fanout_tasks, 8),
    }
}
