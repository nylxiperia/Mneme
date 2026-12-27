mod cli_args;

use cli_args::{CliCommand, parse_cli};
use mneme::bench::run_wal_fanout_benchmark;
use mneme::blob::BlobStore;
use mneme::cli_m3::{PatchSpec, apply_semantic_patch, run_blame, run_explain_slice, run_simulate_cli};
use mneme::eval_harness::run_eval_benchmark;
use mneme::ir::{EffectId, OperationId, Val};
use mneme::ledger::Ledger;
use mneme::live::{
    LiveMigrateConfig, LiveMigrateOutcome, LiveRunConfig, LiveRunMode, execute_live_migration,
    run_live_workflow,
};
use mneme::lsp::run_lsp_stdio;
use mneme::mcp::run_mcp_stdio;
use mneme::scenarios::run_all_m1_scenarios;
use mneme::schema::{FmtErrorReport, PatchErrorReport, export_schema};
use mneme::sim::FaultSchedule;
use mneme::syntax::{
    SourcePatchSpec, apply_source_patch, check_mneme, compile_mneme, format_mneme,
    load_program_auto,
};
use mneme::verify::{EpistemicContext, RolloutDecision, verify_takeover};
use mneme::worker::{StdioWorkerClient, run_builtin_worker_stdio};
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

fn print_json<T: serde::Serialize>(v: &T) -> ExitCode {
    match serde_json::to_string_pretty(v) {
        Ok(s) => {
            println!("{s}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("json serialization error: {e}");
            ExitCode::FAILURE
        }
    }
}

fn paths_alias(a: &str, b: &str) -> bool {
    let pa = PathBuf::from(a);
    let pb = PathBuf::from(b);
    if let (Ok(ca), Ok(cb)) = (fs::canonicalize(&pa), fs::canonicalize(&pb)) {
        return ca == cb;
    }
    let norm = |p: &std::path::Path| -> PathBuf {
        if let Some(parent) = p.parent().filter(|d| !d.as_os_str().is_empty())
            && let Ok(cp) = fs::canonicalize(parent)
            && let Some(name) = p.file_name()
        {
            return cp.join(name);
        }
        p.to_path_buf()
    };
    let na = norm(&pa);
    let nb = norm(&pb);
    #[cfg(windows)]
    {
        na.to_string_lossy()
            .eq_ignore_ascii_case(&nb.to_string_lossy())
    }
    #[cfg(not(windows))]
    {
        na == nb
    }
}

fn main() -> ExitCode {
    let cmd = match parse_cli() {
        Ok(c) => c,
        Err(msg) => {
            eprintln!("{msg}");
            return ExitCode::FAILURE;
        }
    };

    match cmd {
        CliCommand::Check { file } => {
            let src = match fs::read_to_string(&file) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("read `{file}`: {e}");
                    return ExitCode::FAILURE;
                }
            };
            let report = check_mneme(&src);
            let ok = report.ok;
            let _ = print_json(&report);
            if ok { ExitCode::SUCCESS } else { ExitCode::from(2) }
        }
        CliCommand::Fmt {
            file,
            write_inplace,
        } => {
            let src = match fs::read_to_string(&file) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("read `{file}`: {e}");
                    return ExitCode::FAILURE;
                }
            };
            match format_mneme(&src) {
                Ok(formatted) => {
                    if write_inplace {
                        if let Err(e) = atomic_write_file(&file, formatted.as_bytes()) {
                            eprintln!("write `{file}`: {e}");
                            return ExitCode::FAILURE;
                        }
                    } else {
                        print!("{formatted}");
                    }
                    ExitCode::SUCCESS
                }
                Err(diagnostics) => {
                    let _ = print_json(&FmtErrorReport {
                        schema_version: "mneme.fmt.v1".to_string(),
                        ok: false,
                        diagnostics,
                    });
                    ExitCode::from(2)
                }
            }
        }
        CliCommand::EmitIr { file, out } => {
            if let Some(ref out_path) = out
                && paths_alias(&file, out_path)
            {
                eprintln!(
                    "refusing to overwrite source `{file}` with emitted IR JSON (`--out {out_path}` aliases input)"
                );
                return ExitCode::FAILURE;
            }
            let src = match fs::read_to_string(&file) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("read `{file}`: {e}");
                    return ExitCode::FAILURE;
                }
            };
            match compile_mneme(&src) {
                Ok(prog) => {
                    let serialized = match serde_json::to_string_pretty(&prog) {
                        Ok(s) => s,
                        Err(e) => {
                            eprintln!("serialize IR: {e}");
                            return ExitCode::FAILURE;
                        }
                    };
                    if let Err(e) = serde_json::from_str::<mneme::ir::Program>(&serialized) {
                        eprintln!("emitted IR failed reload verification: {e}");
                        return ExitCode::FAILURE;
                    }
                    if let Some(out_path) = out {
                        if let Err(e) = atomic_write_file(&out_path, serialized.as_bytes()) {
                            eprintln!("write `{out_path}`: {e}");
                            return ExitCode::FAILURE;
                        }
                        ExitCode::SUCCESS
                    } else {
                        println!("{serialized}");
                        ExitCode::SUCCESS
                    }
                }
                Err(rep) => {
                    let _ = print_json(&rep);
                    ExitCode::from(2)
                }
            }
        }
        CliCommand::Explain {
            program,
            ledger,
            instance,
            retirement,
        } => {
            let prog = match load_program_auto(&program) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("load program `{program}`: {e}");
                    return ExitCode::FAILURE;
                }
            };
            let ledger_opt = match ledger {
                Some(ref p) => match Ledger::open_existing_read_only(&PathBuf::from(p)) {
                    Ok(l) => Some(l),
                    Err(e) => {
                        eprintln!("open ledger `{p}`: {e:?}");
                        return ExitCode::FAILURE;
                    }
                },
                None => None,
            };
            let ret_eff = retirement.map(EffectId);
            match run_explain_slice(&prog, ledger_opt.as_ref(), instance.as_deref(), ret_eff.as_ref()) {
                Ok(rep) => print_json(&rep),
                Err(e) => {
                    eprintln!("explain error: {e:?}");
                    ExitCode::FAILURE
                }
            }
        }
        CliCommand::Patch { program, spec, out } => {
            let is_source_patch = PathBuf::from(&program)
                .extension()
                .and_then(|s| s.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("mn"))
                && PathBuf::from(&out)
                    .extension()
                    .and_then(|s| s.to_str())
                    .is_some_and(|e| e.eq_ignore_ascii_case("mn"));
            if is_source_patch {
                let old_src = match fs::read_to_string(&program) {
                    Ok(s) => s,
                    Err(e) => {
                        eprintln!("read `{program}`: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                let spec_val: SourcePatchSpec = match fs::read_to_string(&spec)
                    .map_err(|e| e.to_string())
                    .and_then(|s| serde_json::from_str(&s).map_err(|e| e.to_string()))
                {
                    Ok(s) => s,
                    Err(e) => {
                        eprintln!("load source patch spec error: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                match apply_source_patch(&old_src, &spec_val) {
                    Ok((patched_src, receipt)) => {
                        if let Err(e) = atomic_write_file(&out, patched_src.as_bytes()) {
                            eprintln!("write patched `.mn` `{out}`: {e}");
                            return ExitCode::FAILURE;
                        }
                        print_json(&receipt)
                    }
                    Err(errors) => {
                        let _ = print_json(&PatchErrorReport {
                            schema_version: "mneme.patch_error.v1".to_string(),
                            validated: false,
                            errors,
                        });
                        ExitCode::from(2)
                    }
                }
            } else {
                let prog = match load_program_auto(&program) {
                    Ok(p) => p,
                    Err(e) => {
                        eprintln!("load program error: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                let spec_val: PatchSpec = match fs::read_to_string(&spec)
                    .map_err(|e| e.to_string())
                    .and_then(|s| serde_json::from_str(&s).map_err(|e| e.to_string()))
                {
                    Ok(s) => s,
                    Err(e) => {
                        eprintln!("load patch spec error: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                match apply_semantic_patch(&prog, &spec_val) {
                    Ok((new_prog, receipt)) => {
                        let serialized = match serde_json::to_string_pretty(&new_prog) {
                            Ok(s) => s,
                            Err(e) => {
                                eprintln!("serialize patched program: {e}");
                                return ExitCode::FAILURE;
                            }
                        };
                        if let Err(e) = atomic_write_file(&out, serialized.as_bytes()) {
                            eprintln!("write patched program `{out}`: {e}");
                            return ExitCode::FAILURE;
                        }
                        print_json(&receipt)
                    }
                    Err(errors) => {
                        let _ = print_json(&PatchErrorReport {
                            schema_version: "mneme.patch_error.v1".to_string(),
                            validated: false,
                            errors,
                        });
                        ExitCode::from(2)
                    }
                }
            }
        }
        CliCommand::Verify {
            old,
            new,
            ledger,
            instance,
            args,
            target_effect,
            query_effect,
            items,
            apply_cas,
        } => {
            let old_prog = match load_program_auto(&old) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("load old program: {e}");
                    return ExitCode::FAILURE;
                }
            };
            let new_prog = match load_program_auto(&new) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("load new program: {e}");
                    return ExitCode::FAILURE;
                }
            };
            let wf_args: Vec<Val> = match args {
                Some(raw_or_path) => {
                    let txt = fs::read_to_string(&raw_or_path).unwrap_or(raw_or_path);
                    match serde_json::from_str(&txt) {
                        Ok(v) => v,
                        Err(e) => {
                            eprintln!("parse --args JSON: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                }
                None => Vec::new(),
            };
            let ledger_path = PathBuf::from(&ledger);
            let mut db = if apply_cas {
                if !ledger_path.is_file() {
                    eprintln!("open ledger: file does not exist `{ledger}`");
                    return ExitCode::FAILURE;
                }
                match Ledger::open_file(&ledger_path) {
                    Ok(l) => l,
                    Err(e) => {
                        eprintln!("open ledger: {e:?}");
                        return ExitCode::FAILURE;
                    }
                }
            } else {
                match Ledger::open_existing_read_only(&ledger_path) {
                    Ok(l) => l,
                    Err(e) => {
                        eprintln!("open ledger: {e:?}");
                        return ExitCode::FAILURE;
                    }
                }
            };
            let epi_ctx = match (target_effect, query_effect, items) {
                (Some(te), Some(qe), Some(items_csv)) => {
                    let item_list: Vec<String> = items_csv
                        .split(',')
                        .map(str::trim)
                        .filter(|s| !s.is_empty())
                        .map(str::to_string)
                        .collect();
                    Some(EpistemicContext::for_snapshot(
                        EffectId(te),
                        EffectId(qe),
                        item_list,
                    ))
                }
                _ => None,
            };

            let report = verify_takeover(&old_prog, &new_prog, &wf_args, &mut db, &instance, epi_ctx.as_ref());
            let mut cas_conflict = false;
            if apply_cas && let Some(ref ticket) = report.takeover_ticket {
                match db.try_upgrade_cas_authorized(ticket, 9_999) {
                    Ok(mneme::ledger::CasOutcome::Upgraded { .. }) => {}
                    Ok(conflict @ mneme::ledger::CasOutcome::Conflict { .. }) => {
                        eprintln!("CAS upgrade conflict: {conflict:?}");
                        cas_conflict = true;
                    }
                    Err(e) => {
                        eprintln!("CAS upgrade error: {e:?}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            let code = if cas_conflict {
                ExitCode::from(4)
            } else {
                match report.decision {
                    RolloutDecision::Upgrade => ExitCode::SUCCESS,
                    RolloutDecision::Reject { .. } => ExitCode::from(2),
                    RolloutDecision::Migrate { .. } | RolloutDecision::Pin { .. } => ExitCode::from(3),
                }
            };
            let _ = print_json(&report);
            code
        }
        CliCommand::Simulate {
            program,
            ledger,
            instance,
            args,
            faults,
        } => {
            let prog = match load_program_auto(&program) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("load program: {e}");
                    return ExitCode::FAILURE;
                }
            };
            let wf_args: Vec<Val> = match args {
                Some(raw_or_path) => {
                    let txt = fs::read_to_string(&raw_or_path).unwrap_or(raw_or_path);
                    match serde_json::from_str(&txt) {
                        Ok(v) => v,
                        Err(e) => {
                            eprintln!("parse --args JSON: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                }
                None => Vec::new(),
            };
            let fault_sched: FaultSchedule = match faults {
                Some(p) => match fs::read_to_string(&p)
                    .map_err(|e| e.to_string())
                    .and_then(|s| serde_json::from_str(&s).map_err(|e| e.to_string()))
                {
                    Ok(f) => f,
                    Err(e) => {
                        eprintln!("load --faults `{p}`: {e}");
                        return ExitCode::FAILURE;
                    }
                },
                None => FaultSchedule::default(),
            };
            let mut db = match Ledger::open_file(&PathBuf::from(&ledger)) {
                Ok(l) => l,
                Err(e) => {
                    eprintln!("open ledger: {e:?}");
                    return ExitCode::FAILURE;
                }
            };
            match run_simulate_cli(&prog, &mut db, &instance, wf_args, fault_sched, 100) {
                Ok(rep) => print_json(&rep),
                Err(e) => {
                    eprintln!("simulate error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        CliCommand::Blame {
            ledger,
            instance,
            op_key,
        } => {
            let mut db = match Ledger::open_existing_read_only(&PathBuf::from(&ledger)) {
                Ok(l) => l,
                Err(e) => {
                    eprintln!("open ledger: {e:?}");
                    return ExitCode::FAILURE;
                }
            };
            match run_blame(&mut db, &instance, op_key.as_deref()) {
                Ok(rep) => print_json(&rep),
                Err(e) => {
                    eprintln!("blame error: {e:?}");
                    ExitCode::FAILURE
                }
            }
        }
        CliCommand::Run {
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
        } => {
            let prog = match load_program_auto(&program) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("load program: {e}");
                    return ExitCode::FAILURE;
                }
            };
            let mode = if let Some(raw_ev) = late_event {
                let txt = fs::read_to_string(&raw_ev).unwrap_or(raw_ev);
                let ev: Val = match serde_json::from_str(&txt) {
                    Ok(v) => v,
                    Err(e) => {
                        eprintln!("parse --late-event JSON: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                LiveRunMode::LateEvent {
                    event: ev,
                    target_op: OperationId::new(
                        instance.clone(),
                        target_effect.unwrap_or_default(),
                        target_key.unwrap_or_default(),
                    ),
                }
            } else if let Some(raw_ev) = recover_unknown {
                let txt = fs::read_to_string(&raw_ev).unwrap_or(raw_ev);
                let ev: Val = match serde_json::from_str(&txt) {
                    Ok(v) => v,
                    Err(e) => {
                        eprintln!("parse --recover-unknown JSON: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                LiveRunMode::UnknownRecovery {
                    event: ev,
                    target_op: OperationId::new(
                        instance.clone(),
                        target_effect.unwrap_or_default(),
                        target_key.unwrap_or_default(),
                    ),
                }
            } else {
                let wf_args: Vec<Val> = match args {
                    Some(raw_or_path) => {
                        let txt = fs::read_to_string(&raw_or_path).unwrap_or(raw_or_path);
                        match serde_json::from_str(&txt) {
                            Ok(v) => v,
                            Err(e) => {
                                eprintln!("parse --args JSON: {e}");
                                return ExitCode::FAILURE;
                            }
                        }
                    }
                    None => Vec::new(),
                };
                LiveRunMode::Workflow(wf_args)
            };

            let mut db = match Ledger::open_file(&PathBuf::from(&ledger)) {
                Ok(l) => l,
                Err(e) => {
                    eprintln!("open ledger: {e}");
                    return ExitCode::FAILURE;
                }
            };
            // Default to persistent `<ledger>.blobs` so cross-process resume can always resolve
            // spilled BlobRefs symmetrically with the first run (closes P1-04!).
            let default_blob_dir = format!("{ledger}.blobs");
            let resolved_blob_dir = blob_dir.as_deref().unwrap_or(&default_blob_dir);
            let mut blobs = match BlobStore::open_dir(resolved_blob_dir) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("open blob-dir `{resolved_blob_dir}`: {e}");
                    return ExitCode::FAILURE;
                }
            };
            let wargs_ref: Vec<&str> = worker_args.iter().map(String::as_str).collect();
            let mut client = match StdioWorkerClient::spawn(&worker, &wargs_ref) {
                Ok(c) => c,
                Err(e) => {
                    eprintln!("spawn worker `{worker}`: {e}");
                    return ExitCode::FAILURE;
                }
            };
            let mut cfg = LiveRunConfig::default();
            if let Some(ms) = now_ms {
                cfg.now_ms = ms;
            }
            if let Some(ms) = deadline_ms {
                cfg.deadline_ms = ms;
            }
            if let Some(max_b) = max_inline_bytes {
                cfg.max_inline_bytes = max_b;
            }
            cfg.retry_unknown_on_restart = retry_unknown;

            let run_res = run_live_workflow(&prog, &mut db, &mut blobs, &mut client, &instance, mode, &cfg);
            let _ = client.shutdown();
            match run_res {
                Ok(rep) => print_json(&rep),
                Err(e) => {
                    eprintln!("run error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        CliCommand::Migrate {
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
        } => {
            let old_prog = match load_program_auto(&old) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("load old program: {e}");
                    return ExitCode::FAILURE;
                }
            };
            let new_prog = match load_program_auto(&new) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("load new program: {e}");
                    return ExitCode::FAILURE;
                }
            };
            let wf_args: Vec<Val> = match args {
                Some(raw_or_path) => {
                    let txt = fs::read_to_string(&raw_or_path).unwrap_or(raw_or_path);
                    match serde_json::from_str(&txt) {
                        Ok(v) => v,
                        Err(e) => {
                            eprintln!("parse --args JSON: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                }
                None => Vec::new(),
            };
            let ledger_path = PathBuf::from(&ledger);
            let mut db = if dry_run {
                match Ledger::open_existing_read_only(&ledger_path) {
                    Ok(l) => l,
                    Err(e) => {
                        eprintln!("open ledger (read-only dry-run): {e}");
                        return ExitCode::FAILURE;
                    }
                }
            } else {
                if !ledger_path.is_file() {
                    eprintln!("open ledger: file does not exist `{ledger}`");
                    return ExitCode::FAILURE;
                }
                match Ledger::open_file(&ledger_path) {
                    Ok(l) => l,
                    Err(e) => {
                        eprintln!("open ledger: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            };
            // Dry-run guarantees zero filesystem side effects (never create `--blob-dir` or `.pins.lock`; closes P2-02!).
            let mut blobs = if dry_run {
                BlobStore::in_memory()
            } else {
                match blob_dir {
                    Some(ref dir) => match BlobStore::open_dir(dir) {
                        Ok(b) => b,
                        Err(e) => {
                            eprintln!("open blob-dir `{dir}`: {e}");
                            return ExitCode::FAILURE;
                        }
                    },
                    None => BlobStore::in_memory(),
                }
            };
            let epi_ctx = match (target_effect, query_effect, items) {
                (Some(te), Some(qe), Some(items_csv)) => {
                    let item_list: Vec<String> = items_csv
                        .split(',')
                        .map(str::trim)
                        .filter(|s| !s.is_empty())
                        .map(str::to_string)
                        .collect();
                    Some(EpistemicContext::for_snapshot(
                        EffectId(te),
                        EffectId(qe),
                        item_list,
                    ))
                }
                _ => None,
            };
            let mut worker_client = match (dry_run, worker) {
                (false, Some(ref wcmd)) => {
                    let wargs_ref: Vec<&str> = worker_args.iter().map(String::as_str).collect();
                    match StdioWorkerClient::spawn(wcmd, &wargs_ref) {
                        Ok(c) => Some(c),
                        Err(e) => {
                            eprintln!("spawn old worker `{wcmd}`: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                }
                _ => None,
            };
            let mut cfg = LiveMigrateConfig {
                dry_run,
                ..LiveMigrateConfig::default()
            };
            if let Some(ms) = now_ms {
                cfg.now_ms = ms;
            }
            if let Some(ms) = deadline_ms {
                cfg.deadline_ms = ms;
            }

            let mig_res = execute_live_migration(
                &old_prog,
                &new_prog,
                &wf_args,
                &mut db,
                &mut blobs,
                worker_client.as_mut(),
                &instance,
                epi_ctx.as_ref(),
                &cfg,
            );
            if let Some(c) = worker_client {
                let _ = c.shutdown();
            }
            match mig_res {
                Ok(rep) => {
                    let code = match rep.outcome {
                        LiveMigrateOutcome::Upgraded
                        | LiveMigrateOutcome::MigratedAndUpgraded
                        | LiveMigrateOutcome::DryRunUpgradeReady
                        | LiveMigrateOutcome::DryRunMigratePlan => ExitCode::SUCCESS,
                        LiveMigrateOutcome::Rejected
                        | LiveMigrateOutcome::PostPreFetchRejected => ExitCode::from(2),
                        LiveMigrateOutcome::Pinned
                        | LiveMigrateOutcome::PostPreFetchNotUpgradeable => ExitCode::from(3),
                        LiveMigrateOutcome::CasConflict => ExitCode::from(4),
                    };
                    let _ = print_json(&rep);
                    code
                }
                Err(e) => {
                    eprintln!("migrate error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        CliCommand::Lsp => match run_lsp_stdio() {
            Ok(code) => ExitCode::from(code as u8),
            Err(e) => {
                eprintln!("lsp error: {e}");
                ExitCode::FAILURE
            }
        },
        CliCommand::Mcp => match run_mcp_stdio() {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("mcp error: {e}");
                ExitCode::FAILURE
            }
        },
        CliCommand::Schema { target, out } => {
            let doc = export_schema(target);
            let serialized = match serde_json::to_string_pretty(&doc) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("serialize schema: {e}");
                    return ExitCode::FAILURE;
                }
            };
            if let Some(out_path) = out {
                if let Err(e) = atomic_write_file(&out_path, serialized.as_bytes()) {
                    eprintln!("write `{out_path}`: {e}");
                    return ExitCode::FAILURE;
                }
                ExitCode::SUCCESS
            } else {
                println!("{serialized}");
                ExitCode::SUCCESS
            }
        }
        CliCommand::EvalBench { json } => {
            let report = run_eval_benchmark();
            if json {
                let _ = print_json(&report);
            } else {
                println!("=== Mneme Empirical Agent-Oriented Language Eval Harness ===");
                println!(
                    "Workflows: {} | .mn: {} B vs Pretty JSON: {} B (-{}%) / Compact JSON: {} B (-{}%) | Fmt Idempotent & Hash-Invariant: {}",
                    report.workflows_tested,
                    report.total_mn_bytes,
                    report.total_ir_json_bytes,
                    report.overall_byte_reduction_pct,
                    report.total_ir_json_compact_bytes,
                    report.overall_compact_byte_reduction_pct,
                    report.all_fmt_idempotent_and_hash_invariant
                );
                for w in &report.token_efficiency {
                    println!(
                        "  [WF] {:<20} .mn={:>4}B (~{:>3} byte/4)  pretty={:>5}B (-{:>2}%)  compact={:>5}B (-{:>2}%)  compile={}us",
                        w.name,
                        w.mn_bytes,
                        w.mn_est_tokens,
                        w.ir_json_bytes,
                        w.byte_reduction_pct,
                        w.ir_json_compact_bytes,
                        w.compact_byte_reduction_pct,
                        w.compile_us
                    );
                }
                println!(
                    "Defect Interception: {}/{} | Positive Controls: {}/{} (Syntax/Lower/L0/L1/L2/L3/L4)",
                    report.defect_probes_intercepted,
                    report.defect_probes_total,
                    report.positive_controls_passed,
                    report.positive_controls_total
                );
                for p in &report.defect_probes {
                    let tag = if p.intercepted && p.positive_control_passed {
                        "CAUGHT+CTRL"
                    } else if p.intercepted {
                        "CAUGHT(CTRL_FAIL)"
                    } else {
                        "MISSED"
                    };
                    println!(
                        "  [{tag:<11}] {:<34} layer={:<13} {:>5}us  {}",
                        p.id, p.expected_layer, p.latency_us, p.diagnostic_excerpt
                    );
                }
            }
            if report.all_fmt_idempotent_and_hash_invariant
                && report.defect_probes_intercepted == report.defect_probes_total
                && report.positive_controls_passed == report.positive_controls_total
            {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        CliCommand::DemoM1 { json, compact } => {
            let summary = run_all_m1_scenarios();
            if json {
                let _ = print_json(&summary);
            } else {
                println!("=== Mneme M1 Cross-Version Takeover & Epistemic Verification Suite ===");
                println!(
                    "Passed: {}/{} | False-Accepts: {} | Safe-Upgrades: {}/{} | Migrations Synthesized: {} | PINs: {}",
                    summary.passed,
                    summary.total,
                    summary.false_accepts,
                    summary.safe_upgrades_passed,
                    summary.safe_upgrades_total,
                    summary.migrations_synthesized,
                    summary.pin_count
                );
                if !compact {
                    println!("-----------------------------------------------------------------------");
                    for o in &summary.outcomes {
                        let status = if o.passed { "PASS" } else { "FAIL" };
                        println!(
                            "[{}] #{:02} {:<56} expect={:<18} actual={}",
                            status, o.id, o.name, o.expected_decision, o.actual_decision
                        );
                        println!(
                            "       coverage: L1_replayed={} | L2_unsettled={} | L3_faults={}",
                            o.report.l1_replayed_ops,
                            o.report.l2_unsettled_obligations,
                            o.report.l3_fault_scenarios_run
                        );
                        if let Some(w) = &o.report.epistemic_witness {
                            println!(
                                "       L4 witness: event={} | indistinguishable_worlds={} | additional_bits={} | total_bits={} | w1={} vs w2={}",
                                w.future_event,
                                w.indistinguishable_world_count,
                                w.additional_bits_required,
                                w.total_bits_required,
                                w.required_action_w1,
                                w.required_action_w2
                            );
                        }
                        for note in &o.notes {
                            println!("       note: {note}");
                        }
                    }
                }
            }
            if summary.passed == summary.total {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        CliCommand::BenchWal { tasks, json } => {
            let report = run_wal_fanout_benchmark(tasks);
            if json {
                let _ = print_json(&report);
            } else {
                println!("=== Mneme Empirical SQLite WAL {tasks}-Way Fan-Out Benchmark ===");
                for m in [
                    &report.serialized_writer,
                    &report.group_commit_writer,
                    &report.direct_multi_conn,
                ] {
                    println!(
                        "mode={:<30} ops={:<4} wal_tx={:<4} wall={:>7.2}ms tps={:>7.1}/s p50={:>5.2}ms p95={:>5.2}ms p99={:>5.2}ms max={:>6.2}ms recover={:>5.2}ms wal_only={:>7}B post_ck={:>7}B ({:>4}B/op) busy={}",
                        m.mode,
                        m.total_commits,
                        m.wal_tx_commits,
                        m.total_wall_ms,
                        m.throughput_commits_per_sec,
                        m.write_p50_ms,
                        m.write_p95_ms,
                        m.write_p99_ms,
                        m.write_max_ms,
                        m.cold_reopen_and_replay_ms,
                        m.pre_checkpoint_wal_only_bytes,
                        m.db_plus_wal_bytes,
                        m.bytes_per_commit,
                        m.busy_conflicts
                    );
                }
            }
            ExitCode::SUCCESS
        }
        CliCommand::WorkerMock(opts) => match run_builtin_worker_stdio(&opts) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("worker-mock error: {e:?}");
                ExitCode::FAILURE
            }
        },
    }
}

struct TempFileGuard {
    path: Option<PathBuf>,
}

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        if let Some(p) = self.path.take() {
            let _ = fs::remove_file(p);
        }
    }
}

/// Crash-safe atomic file write via sibling temp file + `sync_all()` + permission preservation +
/// RAII temp cleanup + symlink rejection + `fs::rename()` (closes M3 Severe P1 & M4 P1-10!).
fn atomic_write_file(path: &str, bytes: &[u8]) -> std::io::Result<()> {
    use std::io::Write;
    let dst = PathBuf::from(path);
    let existing_perms = match fs::symlink_metadata(&dst) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidInput,
                    format!("refusing to atomically replace symbolic link `{path}`"),
                ));
            }
            Some(meta.permissions())
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => return Err(e),
    };
    let parent = dst
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| std::path::Path::new("."));
    let file_name = dst
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("mneme_out");
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp = parent.join(format!(".{file_name}.tmp.{}.{nanos}", std::process::id()));
    let mut f = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&tmp)?;
    let mut guard = TempFileGuard {
        path: Some(tmp.clone()),
    };
    f.write_all(bytes)?;
    f.sync_all()?;
    drop(f);
    if let Some(perms) = existing_perms {
        fs::set_permissions(&tmp, perms)?;
    }
    fs::rename(&tmp, &dst)?;
    guard.path = None;
    #[cfg(unix)]
    if let Ok(dir) = fs::File::open(parent) {
        let _ = dir.sync_all();
    }
    Ok(())
}
