//! `mneme` — 40-line Contract CI Auditor, High-Risk Gatekeeper, F13 Zero-Trust Takeover Verifier,
//! High-Fidelity Adversarial Simulation Range, and Exact Oracle for offline PySAT/Z3 synthesis.

use mneme_gate::{
    CONTRACT_DIM, ContractError, ContractSpec, TakeoverWitness, simulate_adversarial,
    verify_takeover_zero_trust,
};
use mneme_kernel::{
    EffectViability, HandoffSearchConfig, KernelVerdict, MinimizeOutcome, ModelError, Policy,
    ResidualVec, minimize_handoff_catalog, solve, solve_handoff_exact, verify_policy_n3,
    verify_policy_pathwise, viable_first_effects,
};
use serde::{Deserialize, Serialize};
use std::env;
use std::fs;
use std::io::{self, BufRead, Write};
use std::process::ExitCode;

fn print_usage() {
    eprintln!(
        "mneme — Open-World Epistemic Recoverability Auditor & Gatekeeper

USAGE:
  mneme audit <contract.toml> [--crash-cuts] [--verify-pathwise] [--json]
  mneme gate <contract.toml> [--crash-cuts] [--json]
  mneme retire <contract.toml> [--minimize-transfer] [--crash-cuts] [--emit-witness <file.json>] [--json]
  mneme verify-handoff <contract.toml> <witness.json> [--now-ms <u64>] [--crash-cuts] [--json]
  mneme sim <contract.toml> [--crash-cuts] [--json]
  mneme oracle <contract.toml> [--crash-cuts]

EXIT CODES:
  0  Safe / Certified / Simulation Passed
  2  Blocked / Unsolvable / OverBudget / F11-F13 Violation
  3  Solver Budget Exceeded (Fail Closed)
  1  Usage / IO / Contract Parse Error"
    );
}

#[derive(Serialize)]
struct AuditOutput {
    contract: String,
    model_digest: String,
    crash_cuts_injected: usize,
    verdict: KernelVerdict,
    n3_verified: bool,
    pathwise_verified: Option<bool>,
}

#[derive(Deserialize)]
struct OracleQuery {
    selection: Vec<bool>,
}

#[derive(Serialize)]
struct OracleReply {
    feasible: bool,
    status: String,
    worst_primary_cost: Option<u64>,
    witness_states: Vec<String>,
    policy_nodes: Option<usize>,
}

#[derive(Debug)]
enum MinCompileErr {
    Model(ModelError),
    Contract(ContractError),
}

impl std::fmt::Display for MinCompileErr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            MinCompileErr::Model(e) => write!(f, "model error: {e}"),
            MinCompileErr::Contract(e) => write!(f, "contract error: {e}"),
        }
    }
}

impl From<ModelError> for MinCompileErr {
    fn from(e: ModelError) -> Self {
        Self::Model(e)
    }
}

impl From<ContractError> for MinCompileErr {
    fn from(e: ContractError) -> Self {
        Self::Contract(e)
    }
}

fn emit_json<T: Serialize>(val: &T) -> Result<(), ExitCode> {
    match serde_json::to_string_pretty(val) {
        Ok(s) => {
            println!("{s}");
            Ok(())
        }
        Err(e) => {
            eprintln!("JSON serialization error: {e}");
            Err(ExitCode::from(1))
        }
    }
}

fn solve_compiled(
    compiled: &mneme_gate::CompiledContract,
) -> Result<KernelVerdict, mneme_kernel::ModelError> {
    if compiled.model.has_handoff_boundaries() {
        let cfg = HandoffSearchConfig {
            max_sender_steps: compiled.max_sender_steps,
            max_sender_policies: 512,
        };
        solve_handoff_exact(&compiled.model, &compiled.objective, cfg)
    } else {
        solve(&compiled.model, &compiled.objective)
    }
}

#[derive(Default)]
struct CliFlags {
    json_mode: bool,
    crash_cuts: bool,
    minimize: bool,
    verify_pathwise: bool,
    emit_witness: Option<String>,
    now_ms: u64,
}

fn parse_flags(cmd: &str, args: &[String]) -> Result<CliFlags, String> {
    let mut f = CliFlags::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--json" if cmd != "oracle" => f.json_mode = true,
            "--crash-cuts" => f.crash_cuts = true,
            "--minimize-transfer" if cmd == "retire" => f.minimize = true,
            "--verify-pathwise" if cmd == "audit" => f.verify_pathwise = true,
            "--emit-witness" if cmd == "retire" => {
                let Some(val) = args.get(i + 1) else {
                    return Err("--emit-witness requires a file path".into());
                };
                f.emit_witness = Some(val.clone());
                i += 1;
            }
            "--now-ms" if cmd == "verify-handoff" => {
                let Some(val) = args.get(i + 1) else {
                    return Err("--now-ms requires a u64 timestamp".into());
                };
                f.now_ms = val
                    .parse::<u64>()
                    .map_err(|e| format!("invalid --now-ms '{val}': {e}"))?;
                i += 1;
            }
            other => return Err(format!("unknown or unsupported flag '{other}' for '{cmd}'")),
        }
        i += 1;
    }
    Ok(f)
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        print_usage();
        return ExitCode::from(1);
    }

    let cmd = args[1].as_str();
    let contract_path = &args[2];

    let (witness_arg, flag_slice) = if cmd == "verify-handoff" {
        if args.len() < 4 {
            eprintln!("missing <witness.json>");
            return ExitCode::from(1);
        }
        (Some(args[3].as_str()), &args[4..])
    } else {
        (None, &args[3..])
    };

    let flags = match parse_flags(cmd, flag_slice) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("argument error: {e}");
            return ExitCode::from(1);
        }
    };

    let src = match fs::read_to_string(contract_path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error reading '{contract_path}': {e}");
            return ExitCode::from(1);
        }
    };
    let spec = match ContractSpec::from_toml_str(&src) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("contract parse error: {e}");
            return ExitCode::from(1);
        }
    };

    match cmd {
        "audit" => cmd_audit(&spec, flags.crash_cuts, flags.verify_pathwise, flags.json_mode),
        "gate" => cmd_gate(&spec, flags.crash_cuts, flags.json_mode),
        "retire" => cmd_retire(
            &spec,
            flags.crash_cuts,
            flags.minimize,
            flags.emit_witness.as_deref(),
            flags.json_mode,
        ),
        "verify-handoff" => cmd_verify_handoff(
            &spec,
            witness_arg.unwrap_or_default(),
            flags.now_ms,
            flags.crash_cuts,
            flags.json_mode,
        ),
        "sim" => cmd_sim(&spec, flags.crash_cuts, flags.json_mode),
        "oracle" => cmd_oracle(&spec, flags.crash_cuts),
        _ => {
            print_usage();
            ExitCode::from(1)
        }
    }
}

fn cmd_audit(
    spec: &ContractSpec,
    crash_cuts: bool,
    run_pathwise: bool,
    json_mode: bool,
) -> ExitCode {
    let compiled = match spec.compile(crash_cuts, None) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("compile error: {e}");
            return ExitCode::from(1);
        }
    };
    let verdict = match solve_compiled(&compiled) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("kernel error: {e}");
            return ExitCode::from(1);
        }
    };

    let (n3_ok, pw_ok, code) = match &verdict {
        KernelVerdict::SafeDirect { .. } => (true, run_pathwise.then_some(true), 0u8),
        KernelVerdict::SafeWithPlan {
            worst_primary_cost,
            policy,
            ..
        } => {
            let n3 = verify_policy_n3(
                &compiled.model,
                &compiled.objective,
                policy,
                Some(*worst_primary_cost),
            )
            .is_ok();
            let pw = if run_pathwise {
                Some(
                    verify_policy_pathwise(
                        &compiled.model,
                        &compiled.objective,
                        policy,
                        Some(*worst_primary_cost),
                    )
                    .is_ok(),
                )
            } else {
                None
            };
            let ok = n3 && pw.unwrap_or(true);
            (n3, pw, if ok { 0 } else { 2 })
        }
        KernelVerdict::OverBudget { .. } | KernelVerdict::Unsolvable { .. } => (false, None, 2),
        KernelVerdict::SolverBudgetExceeded { .. } => (false, None, 3),
    };

    if json_mode {
        let out = AuditOutput {
            contract: compiled.name.clone(),
            model_digest: compiled.model.digest().to_hex(),
            crash_cuts_injected: compiled.crash_cuts_injected,
            verdict,
            n3_verified: n3_ok,
            pathwise_verified: pw_ok,
        };
        if let Err(ec) = emit_json(&out) {
            return ec;
        }
    } else {
        println!(
            "Contract: {}  (digest: {}..., crash_cuts: {})",
            compiled.name,
            &compiled.model.digest().to_hex()[..16],
            compiled.crash_cuts_injected
        );
        match &verdict {
            KernelVerdict::SafeDirect { .. } => println!("PASS  SafeDirect (cost=0)"),
            KernelVerdict::SafeWithPlan {
                worst_primary_cost,
                policy,
                ..
            } => println!(
                "PASS  SafeWithPlan (worst_cost={worst_primary_cost}, dag_nodes={}, n3={n3_ok}, pathwise={pw_ok:?})",
                policy.nodes.len()
            ),
            KernelVerdict::OverBudget {
                min_required_primary_cost,
                cap,
                ..
            } => println!("FAIL  OverBudget (min_required={min_required_primary_cost} > cap={cap})"),
            KernelVerdict::Unsolvable {
                reason,
                witness_states,
                ..
            } => {
                let names: Vec<&str> = witness_states
                    .iter()
                    .map(|s| compiled.id_to_state[s.0 as usize].as_str())
                    .collect();
                println!("FAIL  Unsolvable ({reason:?}, states={names:?})");
            }
            KernelVerdict::SolverBudgetExceeded { expanded, limit, .. } => {
                println!("FAIL  SolverBudgetExceeded (expanded={expanded}, limit={limit})");
            }
        }
    }
    ExitCode::from(code)
}

fn cmd_gate(spec: &ContractSpec, crash_cuts: bool, json_mode: bool) -> ExitCode {
    let compiled = match spec.compile(crash_cuts, None) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("compile error: {e}");
            return ExitCode::from(1);
        }
    };
    let cfg = HandoffSearchConfig {
        max_sender_steps: compiled.max_sender_steps,
        max_sender_policies: 512,
    };
    let reports = match viable_first_effects(&compiled.model, &compiled.objective, cfg) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("gate error: {e}");
            return ExitCode::from(1);
        }
    };

    let any_safe = reports
        .iter()
        .any(|r| matches!(r.viability, EffectViability::Safe { .. }));
    let any_budget = reports
        .iter()
        .any(|r| matches!(r.viability, EffectViability::SolverBudgetExceeded));

    if json_mode {
        if let Err(ec) = emit_json(&reports) {
            return ec;
        }
    } else {
        println!("Last Safe Exit Gate — {}", compiled.name);
        println!("{:<32} RESULT", "ACTION");
        println!("{}", "-".repeat(64));
        for r in &reports {
            let status = match r.viability {
                EffectViability::Safe { worst_primary_cost } => {
                    format!("SAFE (worst_cost={worst_primary_cost})")
                }
                EffectViability::GuardViolated => "GUARD_VIOLATED".into(),
                EffectViability::OverBudget {
                    min_required_primary_cost,
                    cap,
                } => format!("OVER_BUDGET ({min_required_primary_cost} > {cap})"),
                EffectViability::LastSafeExitViolation => "LAST_SAFE_EXIT_VIOLATION".into(),
                EffectViability::SolverBudgetExceeded => "SOLVER_BUDGET_EXCEEDED".into(),
            };
            println!("{:<32} {status}", r.label);
        }
    }
    // P1-10: Budget exhaustion takes strict fail-closed precedence over partial Safe hits!
    if any_budget {
        ExitCode::from(3)
    } else if any_safe {
        ExitCode::from(0)
    } else {
        ExitCode::from(2)
    }
}

fn write_witness_file(path: &str, witness: &TakeoverWitness) -> Result<(), ExitCode> {
    let j = match serde_json::to_string_pretty(witness) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("failed to serialize witness: {e}");
            return Err(ExitCode::from(1));
        }
    };
    if let Err(e) = fs::write(path, j) {
        eprintln!("failed to write witness '{path}': {e}");
        return Err(ExitCode::from(1));
    }
    Ok(())
}

fn cmd_retire(
    spec: &ContractSpec,
    crash_cuts: bool,
    minimize: bool,
    emit_witness: Option<&str>,
    json_mode: bool,
) -> ExitCode {
    if !minimize || spec.catalog.is_empty() {
        let compiled = match spec.compile(crash_cuts, None) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("compile error: {e}");
                return ExitCode::from(1);
            }
        };
        let verdict = match solve_compiled(&compiled) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("retire error: {e}");
                return ExitCode::from(1);
            }
        };
        if let Some(wpath) = emit_witness
            && let KernelVerdict::SafeWithPlan { policy, .. } = &verdict
        {
            let witness = TakeoverWitness {
                contract_name: compiled.name.clone(),
                model_digest: compiled.model.digest(),
                catalog_selection: vec![],
                transferred_evidence: vec![],
                steps_already_used: 0,
                accumulated_residuals: ResidualVec([0; CONTRACT_DIM]),
                residual_caps: compiled.objective.residual_caps,
                max_steps: compiled.objective.max_steps,
                policy: policy.clone(),
                assumptions: compiled.model.assumptions.clone(),
            };
            if let Err(ec) = write_witness_file(wpath, &witness) {
                return ec;
            }
        }
        return cmd_audit(spec, crash_cuts, false, json_mode);
    }

    let base_compiled = match spec.compile(crash_cuts, None) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("compile error: {e}");
            return ExitCode::from(1);
        }
    };
    let items = spec.catalog_items();
    let cfg = HandoffSearchConfig {
        max_sender_steps: base_compiled.max_sender_steps,
        max_sender_policies: 512,
    };

    let result = minimize_handoff_catalog::<CONTRACT_DIM, MinCompileErr, _>(
        &items,
        &base_compiled.objective,
        cfg,
        |sel| spec.compile(crash_cuts, Some(sel)).map(|c| c.model).map_err(MinCompileErr::from),
    );

    match result {
        Err(e) => {
            eprintln!("minimize error: {e}");
            ExitCode::from(1)
        }
        Ok(MinimizeOutcome::BudgetExceeded { subsets_checked }) => {
            if json_mode {
                let _ = emit_json(&serde_json::json!({
                    "status": "SOLVER_BUDGET_EXCEEDED",
                    "contract": spec.name,
                    "subsets_checked": subsets_checked,
                }));
            } else {
                println!(
                    "FAIL  SolverBudgetExceeded after checking {subsets_checked} subsets (cannot prove minimality)."
                );
            }
            ExitCode::from(3)
        }
        Ok(MinimizeOutcome::ProvenInfeasible { subsets_refuted }) => {
            if json_mode {
                let _ = emit_json(&serde_json::json!({
                    "status": "INFEASIBLE",
                    "contract": spec.name,
                    "subsets_refuted": subsets_refuted,
                }));
            } else {
                println!(
                    "FAIL  No catalog subset suffices to guarantee F11 recoverability ({subsets_refuted} subsets refuted)."
                );
            }
            ExitCode::from(2)
        }
        Ok(MinimizeOutcome::Optimal(res)) => {
            if let Some(wpath) = emit_witness {
                let mut sel = vec![false; items.len()];
                for &idx in &res.chosen_indices {
                    sel[idx] = true;
                }
                let win_compiled = match spec.compile(crash_cuts, Some(&sel)) {
                    Ok(c) => c,
                    Err(e) => {
                        eprintln!("compile error emitting witness: {e}");
                        return ExitCode::from(1);
                    }
                };
                let witness = TakeoverWitness {
                    contract_name: win_compiled.name.clone(),
                    model_digest: win_compiled.model.digest(),
                    catalog_selection: sel,
                    transferred_evidence: vec![],
                    steps_already_used: 0,
                    accumulated_residuals: ResidualVec([0; CONTRACT_DIM]),
                    residual_caps: win_compiled.objective.residual_caps,
                    max_steps: win_compiled.objective.max_steps,
                    policy: res.policy.clone(),
                    assumptions: win_compiled.model.assumptions.clone(),
                };
                if let Err(ec) = write_witness_file(wpath, &witness) {
                    return ec;
                }
            }
            if json_mode {
                if let Err(ec) = emit_json(&res) {
                    return ec;
                }
            } else {
                println!("PASS  Minimum Sufficient Handoff — {}", spec.name);
                println!("  Chosen transfer/capability set: {:?}", res.chosen_ids);
                println!(
                    "  Total catalog cost: {}  (proven optimal: {} cheaper subsets refuted)",
                    res.total_catalog_cost, res.subsets_refuted
                );
                println!(
                    "  Remaining worst-case recovery cost: {}  (N3 certified: {} DAG nodes)",
                    res.worst_recovery_cost, res.certificate.nodes_verified
                );
            }
            ExitCode::from(0)
        }
    }
}

fn cmd_verify_handoff(
    spec: &ContractSpec,
    witness_path: &str,
    now_ms: u64,
    crash_cuts: bool,
    json_mode: bool,
) -> ExitCode {
    let wsrc = match fs::read_to_string(witness_path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error reading witness '{witness_path}': {e}");
            return ExitCode::from(1);
        }
    };
    let witness: TakeoverWitness = match serde_json::from_str(&wsrc) {
        Ok(w) => w,
        Err(e) => {
            eprintln!("witness parse error: {e}");
            return ExitCode::from(1);
        }
    };
    let sel_opt = (!witness.catalog_selection.is_empty()).then_some(witness.catalog_selection.as_slice());
    let compiled = match spec.compile(crash_cuts, sel_opt) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("compile error: {e}");
            return ExitCode::from(1);
        }
    };
    match verify_takeover_zero_trust(&compiled, &witness, now_ms) {
        Ok(vt) => {
            if json_mode {
                if let Err(ec) = emit_json(&vt) {
                    return ec;
                }
            } else {
                println!(
                    "PASS  F13 Zero-Trust Takeover Verified (reconstructed_states={:?}, worst_cost={}, total_steps={})",
                    vt.reconstructed_states, vt.worst_primary_cost, vt.max_steps_total
                );
            }
            ExitCode::from(0)
        }
        Err(e) => {
            if json_mode {
                let _ = emit_json(&serde_json::json!({
                    "verified": false,
                    "error": e.to_string(),
                }));
            } else {
                println!("FAIL  F13 Zero-Trust Takeover Rejected: {e}");
            }
            ExitCode::from(2)
        }
    }
}

fn cmd_sim(spec: &ContractSpec, crash_cuts: bool, json_mode: bool) -> ExitCode {
    let compiled = match spec.compile(crash_cuts, None) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("compile error: {e}");
            return ExitCode::from(1);
        }
    };
    let verdict = match solve_compiled(&compiled) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("solve error: {e}");
            return ExitCode::from(1);
        }
    };
    let policy = match verdict {
        KernelVerdict::SafeDirect { .. } => Policy::done(),
        KernelVerdict::SafeWithPlan { policy, .. } => policy,
        KernelVerdict::SolverBudgetExceeded { .. } => {
            if json_mode {
                let _ = emit_json(&verdict);
            } else {
                println!("FAIL  SolverBudgetExceeded (no policy to simulate): {verdict:?}");
            }
            return ExitCode::from(3);
        }
        other => {
            if json_mode {
                let _ = emit_json(&other);
            } else {
                println!("FAIL  No safe policy to simulate: {other:?}");
            }
            return ExitCode::from(2);
        }
    };

    let rep = simulate_adversarial(&compiled, &policy);
    if json_mode {
        if let Err(ec) = emit_json(&rep) {
            return ec;
        }
    } else if rep.passed {
        println!(
            "PASS  Adversarial Simulation — {} (executions={}, handoffs={}, crash_cuts_survived={}, worst_cost={}, max_steps={})",
            rep.contract_name,
            rep.total_executions_checked,
            rep.handoffs_executed,
            rep.crash_cuts_survived,
            rep.worst_primary_cost_observed,
            rep.max_steps_observed
        );
    } else {
        println!(
            "FAIL  Adversarial Simulation — {}: {:?}",
            rep.contract_name, rep.failure_trace
        );
    }
    ExitCode::from(if rep.passed { 0 } else { 2 })
}

/// Line-delimited JSON oracle mode for offline PySAT RC2 / Z3 Logic Benders synthesis!
/// Reads `{"selection":[true,false,...]}` per line and outputs exact F11 feasibility JSON.
fn cmd_oracle(spec: &ContractSpec, crash_cuts: bool) -> ExitCode {
    let stdin = io::stdin();
    let mut stdout = io::stdout().lock();
    for line in stdin.lock().lines() {
        let Ok(raw) = line else { break };
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        let q: OracleQuery = match serde_json::from_str(trimmed) {
            Ok(q) => q,
            Err(e) => {
                let _ = writeln!(stdout, r#"{{"feasible":false,"status":"PARSE_ERROR:{e}"}}"#);
                let _ = stdout.flush();
                continue;
            }
        };
        let compiled = match spec.compile(crash_cuts, Some(&q.selection)) {
            Ok(c) => c,
            Err(e) => {
                let _ = writeln!(stdout, r#"{{"feasible":false,"status":"COMPILE_ERROR:{e}"}}"#);
                let _ = stdout.flush();
                continue;
            }
        };
        let reply = match solve_compiled(&compiled) {
            Ok(KernelVerdict::SafeDirect { .. }) => OracleReply {
                feasible: true,
                status: "SafeDirect".into(),
                worst_primary_cost: Some(0),
                witness_states: vec![],
                policy_nodes: Some(1),
            },
            Ok(KernelVerdict::SafeWithPlan {
                worst_primary_cost,
                policy,
                ..
            }) => {
                let verified = verify_policy_n3(
                    &compiled.model,
                    &compiled.objective,
                    &policy,
                    Some(worst_primary_cost),
                )
                .is_ok();
                OracleReply {
                    feasible: verified,
                    status: if verified {
                        "SafeWithPlan".into()
                    } else {
                        "N3_VERIFY_FAILED".into()
                    },
                    worst_primary_cost: Some(worst_primary_cost),
                    witness_states: vec![],
                    policy_nodes: Some(policy.nodes.len()),
                }
            }
            Ok(KernelVerdict::OverBudget {
                min_required_primary_cost,
                ..
            }) => OracleReply {
                feasible: false,
                status: "OverBudget".into(),
                worst_primary_cost: Some(min_required_primary_cost),
                witness_states: vec![],
                policy_nodes: None,
            },
            Ok(KernelVerdict::Unsolvable { witness_states, .. }) => OracleReply {
                feasible: false,
                status: "Unsolvable".into(),
                worst_primary_cost: None,
                witness_states: witness_states
                    .iter()
                    .map(|s| compiled.id_to_state[s.0 as usize].clone())
                    .collect(),
                policy_nodes: None,
            },
            Ok(KernelVerdict::SolverBudgetExceeded { .. }) => OracleReply {
                feasible: false,
                status: "SolverBudgetExceeded".into(),
                worst_primary_cost: None,
                witness_states: vec![],
                policy_nodes: None,
            },
            Err(e) => OracleReply {
                feasible: false,
                status: format!("ModelError:{e}"),
                worst_primary_cost: None,
                witness_states: vec![],
                policy_nodes: None,
            },
        };
        if let Ok(out) = serde_json::to_string(&reply) {
            let _ = writeln!(stdout, "{out}");
            let _ = stdout.flush();
        }
    }
    ExitCode::from(0)
}
