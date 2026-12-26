//! Language-agnostic Typed Worker Protocol (NDJSON over stdio),
//! Built-in Reference Worker (`mock`), Process-Isolated Subprocess Client (`stdio`, behind `worker-process`),
//! and Bounded Fan-Out Coordinator (`fanout`, behind `worker-process`).

pub mod fanout;
pub mod mock;
pub mod proto;
#[cfg(feature = "worker-process")]
pub mod stdio;

pub use fanout::{BoundedFanOutConfig, FanOutSummary, FanOutTask, execute_bounded_fanout};
pub use mock::{BuiltinWorkerOpts, run_builtin_worker_stdio};
pub use proto::{MAX_NDJSON_LINE_BYTES, WorkerError, WorkerMessage};
#[cfg(feature = "worker-process")]
pub use stdio::{
    StdioWorkerClient, WorkerConformanceResult, verify_worker_idempotency_conformance,
    verify_worker_idempotency_with_side_effect_oracle,
};
