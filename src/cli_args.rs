//! Strict zero-dependency CLI argument parser powered by `lexopt 0.3`.
//! Uniformly enforces required values, rejects unknown/duplicate flags, distinguishes explicitly
//! attached dash-leading values (`--out=-x`) from missing values (`--out --bogus`), and bounds
//! benchmark workloads before opening any database (closes P1-15, P1-16, P2-03).

use lexopt::prelude::*;
use mneme::bench::MAX_BENCH_TASKS;
use mneme::schema::SchemaTarget;
use mneme::worker::BuiltinWorkerOpts;
use std::path::PathBuf;

pub enum CliCommand {
    Check {
        file: String,
    },
    Fmt {
        file: String,
        write_inplace: bool,
    },
    EmitIr {
        file: String,
        out: Option<String>,
    },
    Explain {
        program: String,
        ledger: Option<String>,
        instance: Option<String>,
        retirement: Option<String>,
    },
    Patch {
        program: String,
        spec: String,
        out: String,
    },
    Verify {
        old: String,
        new: String,
        ledger: String,
        instance: String,
        args: Option<String>,
        target_effect: Option<String>,
        query_effect: Option<String>,
        items: Option<String>,
        apply_cas: bool,
    },
    Simulate {
        program: String,
        ledger: String,
        instance: String,
        args: Option<String>,
        faults: Option<String>,
    },
    Blame {
        ledger: String,
        instance: String,
        op_key: Option<String>,
    },
    Run {
        program: String,
        ledger: String,
        instance: String,
        worker: String,
        worker_args: Vec<String>,
        blob_dir: Option<String>,
        args: Option<String>,
        now_ms: Option<u64>,
        deadline_ms: Option<u64>,
        max_inline_bytes: Option<usize>,
        retry_unknown: bool,
        late_event: Option<String>,
        recover_unknown: Option<String>,
        target_effect: Option<String>,
        target_key: Option<String>,
    },
    Migrate {
        old: String,
        new: String,
        ledger: String,
        instance: String,
        worker: Option<String>,
        worker_args: Vec<String>,
        blob_dir: Option<String>,
        args: Option<String>,
        target_effect: Option<String>,
        query_effect: Option<String>,
        items: Option<String>,
        now_ms: Option<u64>,
        deadline_ms: Option<u64>,
        dry_run: bool,
    },
    Lsp,
    Mcp,
    Schema {
        target: SchemaTarget,
        out: Option<String>,
    },
    EvalBench {
        json: bool,
    },
    DemoM1 {
        json: bool,
        compact: bool,
    },
    BenchWal {
        tasks: usize,
        json: bool,
    },
    WorkerMock(BuiltinWorkerOpts),
}

pub const USAGE: &str = "Usage: mneme <check|fmt|emit-ir|explain|patch|verify|simulate|blame|run|migrate|lsp|mcp|schema|eval-bench|demo-m1|bench-wal|worker-mock> [options]";

pub fn parse_cli() -> Result<CliCommand, String> {
    let mut parser = lexopt::Parser::from_env();
    let subcmd = match parser.next().map_err(|e| e.to_string())? {
        None => {
            return Ok(CliCommand::DemoM1 {
                json: false,
                compact: false,
            });
        }
        Some(Value(v)) => v.string().map_err(|e| e.to_string())?,
        Some(Short('h') | Long("help")) => return Err(USAGE.to_string()),
        Some(other) => return Err(format!("unexpected top-level argument `{other:?}`\n{USAGE}")),
    };

    match subcmd.as_str() {
        "check" => parse_check(parser),
        "fmt" => parse_fmt(parser),
        "emit-ir" => parse_emit_ir(parser),
        "explain" => parse_explain(parser),
        "patch" => parse_patch(parser),
        "verify" => parse_verify(parser),
        "simulate" => parse_simulate(parser),
        "blame" => parse_blame(parser),
        "run" => parse_run(parser),
        "migrate" => parse_migrate(parser),
        "lsp" => parse_no_args(parser, CliCommand::Lsp),
        "mcp" => parse_no_args(parser, CliCommand::Mcp),
        "schema" => parse_schema(parser),
        "eval-bench" => parse_eval_bench(parser),
        "demo-m1" | "verify-m1" => parse_demo_m1(parser),
        "bench-wal" => parse_bench_wal(parser),
        "worker-mock" => parse_worker_mock(parser),
        other => Err(format!("unknown subcommand `{other}`\n{USAGE}")),
    }
}

/// Strictly reads a required option value:
/// - Explicitly attached values (`--out=-x`) are accepted verbatim even when starting with `-`.
/// - Unattached tokens starting with `-` (e.g. `--out --bogus`) are rejected as missing values
///   unless `allow_unattached_dash` is true (e.g. JSON args like `-1`).
fn next_opt_str(
    parser: &mut lexopt::Parser,
    flag: &str,
    allow_unattached_dash: bool,
) -> Result<String, String> {
    let (raw, attached) = match parser.optional_value() {
        Some(v) => (v, true),
        None => (
            parser
                .value()
                .map_err(|e| format!("`{flag}` requires a value: {e}"))?,
            false,
        ),
    };
    let s = raw
        .string()
        .map_err(|e| format!("invalid UTF-8 for `{flag}`: {e}"))?;
    if s.is_empty() {
        return Err(format!("`{flag}` value cannot be empty"));
    }
    if !attached && !allow_unattached_dash && s.starts_with('-') {
        return Err(format!(
            "`{flag}` missing value (found flag-like token `{s}`; pass `{flag}={s}` if literal)"
        ));
    }
    Ok(s)
}

fn set_once<T>(slot: &mut Option<T>, val: T, flag: &str) -> Result<(), String> {
    if slot.is_some() {
        return Err(format!("duplicate option `{flag}`"));
    }
    *slot = Some(val);
    Ok(())
}

fn set_once_flag(slot: &mut bool, flag: &str) -> Result<(), String> {
    if *slot {
        return Err(format!("duplicate flag `{flag}`"));
    }
    *slot = true;
    Ok(())
}

fn parse_no_args(mut parser: lexopt::Parser, cmd: CliCommand) -> Result<CliCommand, String> {
    if let Some(arg) = parser.next().map_err(|e| e.to_string())? {
        return Err(format!("unexpected argument `{arg:?}`"));
    }
    Ok(cmd)
}

fn parse_check(mut parser: lexopt::Parser) -> Result<CliCommand, String> {
    let mut file = None;
    while let Some(arg) = parser.next().map_err(|e| e.to_string())? {
        match arg {
            Value(v) => set_once(&mut file, v.string().map_err(|e| e.to_string())?, "<file.mn>")?,
            other => return Err(format!("unknown option `{other:?}` (Usage: mneme check <file.mn>)")),
        }
    }
    let file = file.ok_or_else(|| "Usage: mneme check <file.mn>".to_string())?;
    Ok(CliCommand::Check { file })
}

fn parse_fmt(mut parser: lexopt::Parser) -> Result<CliCommand, String> {
    let mut file = None;
    let mut write_inplace = false;
    while let Some(arg) = parser.next().map_err(|e| e.to_string())? {
        match arg {
            Short('w') | Long("write") => set_once_flag(&mut write_inplace, "--write")?,
            Value(v) => set_once(&mut file, v.string().map_err(|e| e.to_string())?, "<file.mn>")?,
            other => {
                return Err(format!(
                    "unknown option `{other:?}` (Usage: mneme fmt <file.mn> [--write])"
                ));
            }
        }
    }
    let file = file.ok_or_else(|| "Usage: mneme fmt <file.mn> [--write]".to_string())?;
    Ok(CliCommand::Fmt {
        file,
        write_inplace,
    })
}

fn parse_emit_ir(mut parser: lexopt::Parser) -> Result<CliCommand, String> {
    let mut file = None;
    let mut out = None;
    while let Some(arg) = parser.next().map_err(|e| e.to_string())? {
        match arg {
            Long("out") => {
                let v = next_opt_str(&mut parser, "--out", false)?;
                set_once(&mut out, v, "--out")?;
            }
            Value(v) => set_once(&mut file, v.string().map_err(|e| e.to_string())?, "<file.mn>")?,
            other => {
                return Err(format!(
                    "unknown option `{other:?}` (Usage: mneme emit-ir <file.mn> [--out <prog.json>])"
                ));
            }
        }
    }
    let file =
        file.ok_or_else(|| "Usage: mneme emit-ir <file.mn> [--out <prog.json>]".to_string())?;
    Ok(CliCommand::EmitIr { file, out })
}

fn parse_explain(mut parser: lexopt::Parser) -> Result<CliCommand, String> {
    let mut program = None;
    let mut ledger = None;
    let mut instance = None;
    let mut retirement = None;
    while let Some(arg) = parser.next().map_err(|e| e.to_string())? {
        match arg {
            Long("slice") | Long("program") => {
                let v = next_opt_str(&mut parser, "--slice", false)?;
                set_once(&mut program, v, "--slice/--program")?;
            }
            Long("ledger") => {
                let v = next_opt_str(&mut parser, "--ledger", false)?;
                set_once(&mut ledger, v, "--ledger")?;
            }
            Long("instance") => {
                let v = next_opt_str(&mut parser, "--instance", false)?;
                set_once(&mut instance, v, "--instance")?;
            }
            Long("retirement") => {
                let v = next_opt_str(&mut parser, "--retirement", false)?;
                set_once(&mut retirement, v, "--retirement")?;
            }
            other => return Err(format!("unknown option `{other:?}` for `explain`")),
        }
    }
    let program = program.ok_or_else(|| {
        "Usage: mneme explain --slice <program.mn|json> [--ledger <db> --instance <id>] [--retirement <effect_id>]".to_string()
    })?;
    Ok(CliCommand::Explain {
        program,
        ledger,
        instance,
        retirement,
    })
}

fn parse_patch(mut parser: lexopt::Parser) -> Result<CliCommand, String> {
    let mut program = None;
    let mut spec = None;
    let mut out = None;
    while let Some(arg) = parser.next().map_err(|e| e.to_string())? {
        match arg {
            Long("program") => {
                let v = next_opt_str(&mut parser, "--program", false)?;
                set_once(&mut program, v, "--program")?;
            }
            Long("spec") => {
                let v = next_opt_str(&mut parser, "--spec", false)?;
                set_once(&mut spec, v, "--spec")?;
            }
            Long("out") => {
                let v = next_opt_str(&mut parser, "--out", false)?;
                set_once(&mut out, v, "--out")?;
            }
            other => return Err(format!("unknown option `{other:?}` for `patch`")),
        }
    }
    let (Some(program), Some(spec), Some(out)) = (program, spec, out) else {
        return Err("Usage: mneme patch --program <in.mn|json> --spec <patch.json> --out <out.mn|json>".to_string());
    };
    Ok(CliCommand::Patch { program, spec, out })
}

fn parse_verify(mut parser: lexopt::Parser) -> Result<CliCommand, String> {
    let mut old = None;
    let mut new = None;
    let mut ledger = None;
    let mut instance = None;
    let mut args = None;
    let mut target_effect = None;
    let mut query_effect = None;
    let mut items = None;
    let mut apply_cas = false;
    while let Some(arg) = parser.next().map_err(|e| e.to_string())? {
        match arg {
            Long("old") => {
                let v = next_opt_str(&mut parser, "--old", false)?;
                set_once(&mut old, v, "--old")?;
            }
            Long("new") => {
                let v = next_opt_str(&mut parser, "--new", false)?;
                set_once(&mut new, v, "--new")?;
            }
            Long("ledger") => {
                let v = next_opt_str(&mut parser, "--ledger", false)?;
                set_once(&mut ledger, v, "--ledger")?;
            }
            Long("instance") => {
                let v = next_opt_str(&mut parser, "--instance", false)?;
                set_once(&mut instance, v, "--instance")?;
            }
            Long("args") => {
                let v = next_opt_str(&mut parser, "--args", false)?;
                set_once(&mut args, v, "--args")?;
            }
            Long("target-effect") => {
                let v = next_opt_str(&mut parser, "--target-effect", false)?;
                set_once(&mut target_effect, v, "--target-effect")?;
            }
            Long("query-effect") => {
                let v = next_opt_str(&mut parser, "--query-effect", false)?;
                set_once(&mut query_effect, v, "--query-effect")?;
            }
            Long("items") => {
                let v = next_opt_str(&mut parser, "--items", false)?;
                set_once(&mut items, v, "--items")?;
            }
            Long("apply-cas") => set_once_flag(&mut apply_cas, "--apply-cas")?,
            other => return Err(format!("unknown option `{other:?}` for `verify`")),
        }
    }
    let (Some(old), Some(new), Some(ledger), Some(instance)) = (old, new, ledger, instance) else {
        return Err("Usage: mneme verify --old <old.mn|json> --new <new.mn|json> --ledger <db> --instance <id> [--args <json>] [--target-effect <eff> --query-effect <q> --items <csv>] [--apply-cas]".to_string());
    };
    let has_any_epi = target_effect.is_some() || query_effect.is_some() || items.is_some();
    if has_any_epi && (target_effect.is_none() || query_effect.is_none() || items.is_none()) {
        return Err(
            "`--target-effect`, `--query-effect`, and `--items` must be provided together"
                .to_string(),
        );
    }
    Ok(CliCommand::Verify {
        old,
        new,
        ledger,
        instance,
        args,
        target_effect,
        query_effect,
        items,
        apply_cas,
    })
}

fn parse_simulate(mut parser: lexopt::Parser) -> Result<CliCommand, String> {
    let mut program = None;
    let mut ledger = None;
    let mut instance = None;
    let mut args = None;
    let mut faults = None;
    while let Some(arg) = parser.next().map_err(|e| e.to_string())? {
        match arg {
            Long("program") => {
                let v = next_opt_str(&mut parser, "--program", false)?;
                set_once(&mut program, v, "--program")?;
            }
            Long("ledger") => {
                let v = next_opt_str(&mut parser, "--ledger", false)?;
                set_once(&mut ledger, v, "--ledger")?;
            }
            Long("instance") => {
                let v = next_opt_str(&mut parser, "--instance", false)?;
                set_once(&mut instance, v, "--instance")?;
            }
            Long("args") => {
                let v = next_opt_str(&mut parser, "--args", false)?;
                set_once(&mut args, v, "--args")?;
            }
            Long("faults") => {
                let v = next_opt_str(&mut parser, "--faults", false)?;
                set_once(&mut faults, v, "--faults")?;
            }
            other => return Err(format!("unknown option `{other:?}` for `simulate`")),
        }
    }
    let (Some(program), Some(ledger), Some(instance)) = (program, ledger, instance) else {
        return Err("Usage: mneme simulate --program <prog.mn|json> --ledger <db> --instance <id> [--args <json>] [--faults <faults.json>]".to_string());
    };
    Ok(CliCommand::Simulate {
        program,
        ledger,
        instance,
        args,
        faults,
    })
}

fn parse_blame(mut parser: lexopt::Parser) -> Result<CliCommand, String> {
    let mut ledger = None;
    let mut instance = None;
    let mut op_key = None;
    while let Some(arg) = parser.next().map_err(|e| e.to_string())? {
        match arg {
            Long("ledger") => {
                let v = next_opt_str(&mut parser, "--ledger", false)?;
                set_once(&mut ledger, v, "--ledger")?;
            }
            Long("instance") => {
                let v = next_opt_str(&mut parser, "--instance", false)?;
                set_once(&mut instance, v, "--instance")?;
            }
            Long("op-key") => {
                let v = next_opt_str(&mut parser, "--op-key", false)?;
                set_once(&mut op_key, v, "--op-key")?;
            }
            other => return Err(format!("unknown option `{other:?}` for `blame`")),
        }
    }
    let (Some(ledger), Some(instance)) = (ledger, instance) else {
        return Err("Usage: mneme blame --ledger <db> --instance <id> [--op-key <key>]".to_string());
    };
    Ok(CliCommand::Blame {
        ledger,
        instance,
        op_key,
    })
}

fn parse_run(mut parser: lexopt::Parser) -> Result<CliCommand, String> {
    let mut program = None;
    let mut ledger = None;
    let mut instance = None;
    let mut worker = None;
    let mut worker_args = Vec::new();
    let mut blob_dir = None;
    let mut args = None;
    let mut now_ms = None;
    let mut deadline_ms = None;
    let mut max_inline_bytes = None;
    let mut retry_unknown = false;
    let mut late_event = None;
    let mut recover_unknown = None;
    let mut target_effect = None;
    let mut target_key = None;

    while let Some(arg) = parser.next().map_err(|e| e.to_string())? {
        match arg {
            Long("program") => {
                let v = next_opt_str(&mut parser, "--program", false)?;
                set_once(&mut program, v, "--program")?;
            }
            Long("ledger") => {
                let v = next_opt_str(&mut parser, "--ledger", false)?;
                set_once(&mut ledger, v, "--ledger")?;
            }
            Long("instance") => {
                let v = next_opt_str(&mut parser, "--instance", false)?;
                set_once(&mut instance, v, "--instance")?;
            }
            Long("worker") => {
                let v = next_opt_str(&mut parser, "--worker", false)?;
                set_once(&mut worker, v, "--worker")?;
            }
            Long("worker-arg") => {
                // Allow dash-leading worker flags such as `--worker-arg --example-billing`
                let v = next_opt_str(&mut parser, "--worker-arg", true)?;
                worker_args.push(v);
            }
            Long("blob-dir") => {
                let v = next_opt_str(&mut parser, "--blob-dir", false)?;
                set_once(&mut blob_dir, v, "--blob-dir")?;
            }
            Long("args") => {
                let v = next_opt_str(&mut parser, "--args", true)?;
                set_once(&mut args, v, "--args")?;
            }
            Long("now-ms") => {
                let v = next_opt_str(&mut parser, "--now-ms", false)?;
                let n = v
                    .parse::<u64>()
                    .map_err(|_| format!("invalid `--now-ms` integer `{v}`"))?;
                set_once(&mut now_ms, n, "--now-ms")?;
            }
            Long("deadline-ms") => {
                let v = next_opt_str(&mut parser, "--deadline-ms", false)?;
                let n = v
                    .parse::<u64>()
                    .map_err(|_| format!("invalid `--deadline-ms` integer `{v}`"))?;
                set_once(&mut deadline_ms, n, "--deadline-ms")?;
            }
            Long("max-inline-bytes") => {
                let v = next_opt_str(&mut parser, "--max-inline-bytes", false)?;
                let n = v
                    .parse::<usize>()
                    .map_err(|_| format!("invalid `--max-inline-bytes` integer `{v}`"))?;
                set_once(&mut max_inline_bytes, n, "--max-inline-bytes")?;
            }
            Long("retry-unknown") => set_once_flag(&mut retry_unknown, "--retry-unknown")?,
            Long("late-event") => {
                let v = next_opt_str(&mut parser, "--late-event", true)?;
                set_once(&mut late_event, v, "--late-event")?;
            }
            Long("recover-unknown") => {
                let v = next_opt_str(&mut parser, "--recover-unknown", true)?;
                set_once(&mut recover_unknown, v, "--recover-unknown")?;
            }
            Long("target-effect") => {
                let v = next_opt_str(&mut parser, "--target-effect", false)?;
                set_once(&mut target_effect, v, "--target-effect")?;
            }
            Long("target-key") => {
                let v = next_opt_str(&mut parser, "--target-key", false)?;
                set_once(&mut target_key, v, "--target-key")?;
            }
            other => return Err(format!("unknown option `{other:?}` for `run`")),
        }
    }
    let (Some(program), Some(ledger), Some(instance), Some(worker)) =
        (program, ledger, instance, worker)
    else {
        return Err("Usage: mneme run --program <prog.mn|json> --ledger <db> --instance <id> --worker <cmd> [--worker-arg <arg>...] [--blob-dir <dir>] [--args <json>] [--now-ms <ms>] [--deadline-ms <ms>] [--retry-unknown]".to_string());
    };
    if late_event.is_some() && recover_unknown.is_some() {
        return Err("`--late-event` and `--recover-unknown` are mutually exclusive".to_string());
    }
    if (late_event.is_some() || recover_unknown.is_some())
        && (target_effect.is_none() || target_key.is_none())
    {
        return Err(
            "`--late-event` / `--recover-unknown` require both `--target-effect` and `--target-key`"
                .to_string(),
        );
    }
    if (target_effect.is_some() || target_key.is_some())
        && late_event.is_none()
        && recover_unknown.is_none()
    {
        return Err(
            "`--target-effect` and `--target-key` are only valid with `--late-event` or `--recover-unknown`"
                .to_string(),
        );
    }
    Ok(CliCommand::Run {
        program,
        ledger,
        instance,
        worker,
        worker_args,
        blob_dir,
        args,
        now_ms,
        deadline_ms,
        max_inline_bytes,
        retry_unknown,
        late_event,
        recover_unknown,
        target_effect,
        target_key,
    })
}

fn parse_migrate(mut parser: lexopt::Parser) -> Result<CliCommand, String> {
    let mut old = None;
    let mut new = None;
    let mut ledger = None;
    let mut instance = None;
    let mut worker = None;
    let mut worker_args = Vec::new();
    let mut blob_dir = None;
    let mut args = None;
    let mut target_effect = None;
    let mut query_effect = None;
    let mut items = None;
    let mut now_ms = None;
    let mut deadline_ms = None;
    let mut dry_run = false;

    while let Some(arg) = parser.next().map_err(|e| e.to_string())? {
        match arg {
            Long("old") => {
                let v = next_opt_str(&mut parser, "--old", false)?;
                set_once(&mut old, v, "--old")?;
            }
            Long("new") => {
                let v = next_opt_str(&mut parser, "--new", false)?;
                set_once(&mut new, v, "--new")?;
            }
            Long("ledger") => {
                let v = next_opt_str(&mut parser, "--ledger", false)?;
                set_once(&mut ledger, v, "--ledger")?;
            }
            Long("instance") => {
                let v = next_opt_str(&mut parser, "--instance", false)?;
                set_once(&mut instance, v, "--instance")?;
            }
            Long("worker") => {
                let v = next_opt_str(&mut parser, "--worker", false)?;
                set_once(&mut worker, v, "--worker")?;
            }
            Long("worker-arg") => {
                let v = next_opt_str(&mut parser, "--worker-arg", true)?;
                worker_args.push(v);
            }
            Long("blob-dir") => {
                let v = next_opt_str(&mut parser, "--blob-dir", false)?;
                set_once(&mut blob_dir, v, "--blob-dir")?;
            }
            Long("args") => {
                let v = next_opt_str(&mut parser, "--args", true)?;
                set_once(&mut args, v, "--args")?;
            }
            Long("target-effect") => {
                let v = next_opt_str(&mut parser, "--target-effect", false)?;
                set_once(&mut target_effect, v, "--target-effect")?;
            }
            Long("query-effect") => {
                let v = next_opt_str(&mut parser, "--query-effect", false)?;
                set_once(&mut query_effect, v, "--query-effect")?;
            }
            Long("items") => {
                let v = next_opt_str(&mut parser, "--items", false)?;
                set_once(&mut items, v, "--items")?;
            }
            Long("now-ms") => {
                let v = next_opt_str(&mut parser, "--now-ms", false)?;
                let n = v
                    .parse::<u64>()
                    .map_err(|_| format!("invalid `--now-ms` integer `{v}`"))?;
                set_once(&mut now_ms, n, "--now-ms")?;
            }
            Long("deadline-ms") => {
                let v = next_opt_str(&mut parser, "--deadline-ms", false)?;
                let n = v
                    .parse::<u64>()
                    .map_err(|_| format!("invalid `--deadline-ms` integer `{v}`"))?;
                set_once(&mut deadline_ms, n, "--deadline-ms")?;
            }
            Long("dry-run") => set_once_flag(&mut dry_run, "--dry-run")?,
            other => return Err(format!("unknown option `{other:?}` for `migrate`")),
        }
    }
    let (Some(old), Some(new), Some(ledger), Some(instance)) = (old, new, ledger, instance) else {
        return Err("Usage: mneme migrate --old <old.mn|json> --new <new.mn|json> --ledger <db> --instance <id> [--worker <cmd> --worker-arg <arg>...] [--blob-dir <dir>] [--args <json>] [--target-effect <eff> --query-effect <q> --items <csv>] [--dry-run]".to_string());
    };
    let has_any_epi = target_effect.is_some() || query_effect.is_some() || items.is_some();
    if has_any_epi && (target_effect.is_none() || query_effect.is_none() || items.is_none()) {
        return Err(
            "`--target-effect`, `--query-effect`, and `--items` must be provided together"
                .to_string(),
        );
    }
    if worker.is_none() && !worker_args.is_empty() {
        return Err("`--worker-arg` requires `--worker`".to_string());
    }
    Ok(CliCommand::Migrate {
        old,
        new,
        ledger,
        instance,
        worker,
        worker_args,
        blob_dir,
        args,
        target_effect,
        query_effect,
        items,
        now_ms,
        deadline_ms,
        dry_run,
    })
}

fn parse_schema(mut parser: lexopt::Parser) -> Result<CliCommand, String> {
    let mut target: Option<SchemaTarget> = None;
    let mut out = None;
    while let Some(arg) = parser.next().map_err(|e| e.to_string())? {
        match arg {
            Long("target") => {
                let v = next_opt_str(&mut parser, "--target", false)?;
                let parsed = SchemaTarget::parse(&v)?;
                set_once(&mut target, parsed, "--target")?;
            }
            Long("out") => {
                let v = next_opt_str(&mut parser, "--out", false)?;
                set_once(&mut out, v, "--out")?;
            }
            other => {
                return Err(format!(
                    "unknown option `{other:?}` (Usage: mneme schema [--target all|program|worker|cli|grammar] [--out <file.json>])"
                ));
            }
        }
    }
    Ok(CliCommand::Schema {
        target: target.unwrap_or(SchemaTarget::All),
        out,
    })
}

fn parse_eval_bench(mut parser: lexopt::Parser) -> Result<CliCommand, String> {
    let mut json = false;
    while let Some(arg) = parser.next().map_err(|e| e.to_string())? {
        match arg {
            Long("json") => set_once_flag(&mut json, "--json")?,
            other => return Err(format!("unknown option `{other:?}` for `eval-bench`")),
        }
    }
    Ok(CliCommand::EvalBench { json })
}

fn parse_demo_m1(mut parser: lexopt::Parser) -> Result<CliCommand, String> {
    let mut json = false;
    let mut compact = false;
    while let Some(arg) = parser.next().map_err(|e| e.to_string())? {
        match arg {
            Long("json") => set_once_flag(&mut json, "--json")?,
            Long("compact") => set_once_flag(&mut compact, "--compact")?,
            other => return Err(format!("unknown option `{other:?}` for `demo-m1`")),
        }
    }
    if json && compact {
        return Err("`--json` and `--compact` are mutually exclusive".to_string());
    }
    Ok(CliCommand::DemoM1 { json, compact })
}

fn parse_bench_wal(mut parser: lexopt::Parser) -> Result<CliCommand, String> {
    let mut tasks: Option<usize> = None;
    let mut json = false;
    while let Some(arg) = parser.next().map_err(|e| e.to_string())? {
        match arg {
            Long("tasks") => {
                let v = next_opt_str(&mut parser, "--tasks", false)?;
                let n = v
                    .parse::<usize>()
                    .map_err(|_| format!("invalid `--tasks` integer `{v}`"))?;
                if n == 0 || n > MAX_BENCH_TASKS {
                    return Err(format!(
                        "`--tasks` must be in 1..={MAX_BENCH_TASKS} (got {n})"
                    ));
                }
                set_once(&mut tasks, n, "--tasks")?;
            }
            Long("json") => set_once_flag(&mut json, "--json")?,
            other => return Err(format!("unknown option `{other:?}` for `bench-wal`")),
        }
    }
    Ok(CliCommand::BenchWal {
        tasks: tasks.unwrap_or(100),
        json,
    })
}

fn parse_worker_mock(mut parser: lexopt::Parser) -> Result<CliCommand, String> {
    let mut opts = BuiltinWorkerOpts {
        break_idempotency: false,
        silent_side_effect_log: None,
        blob_dir: None,
        spoof_attempt: None,
        emit_unknown: false,
        emit_post_final_chunk: false,
        hang_forever: false,
    };
    while let Some(arg) = parser.next().map_err(|e| e.to_string())? {
        match arg {
            Long("break-idempotency") => {
                set_once_flag(&mut opts.break_idempotency, "--break-idempotency")?;
            }
            Long("silent-side-effect-log") => {
                let v = PathBuf::from(next_opt_str(&mut parser, "--silent-side-effect-log", false)?);
                set_once(&mut opts.silent_side_effect_log, v, "--silent-side-effect-log")?;
            }
            Long("blob-dir") => {
                let v = PathBuf::from(next_opt_str(&mut parser, "--blob-dir", false)?);
                set_once(&mut opts.blob_dir, v, "--blob-dir")?;
            }
            Long("spoof-attempt") => {
                let v = next_opt_str(&mut parser, "--spoof-attempt", false)?;
                set_once(&mut opts.spoof_attempt, v, "--spoof-attempt")?;
            }
            Long("emit-unknown") => set_once_flag(&mut opts.emit_unknown, "--emit-unknown")?,
            Long("emit-post-final-chunk") => {
                set_once_flag(&mut opts.emit_post_final_chunk, "--emit-post-final-chunk")?;
            }
            Long("hang") => set_once_flag(&mut opts.hang_forever, "--hang")?,
            other => return Err(format!("unknown option `{other:?}` for `worker-mock`")),
        }
    }
    Ok(CliCommand::WorkerMock(opts))
}
