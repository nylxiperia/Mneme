//! Fixed-pool bounded fan-out coordinator with cooperative in-flight cancellation and backpressure.

use crate::ir::{AttemptId, EffectId, OperationId, Val};
use crate::ledger::{Ledger, LedgerError, ObligationState, ReceiptOutcome};
use crate::worker::proto::WorkerError;
use serde::{Deserialize, Serialize};
use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, mpsc};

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
