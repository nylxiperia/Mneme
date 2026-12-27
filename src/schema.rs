//! Deterministic Draft 2020-12 JSON Schema & Agent Tool Contract exporter (`mneme schema`).
//! Derived directly from live Rust types via `schemars 1.2` with exact fixed-width integer
//! bounds injected so Draft 2020-12 validators match Rust Serde deserialization exactly (P1-13).

use crate::cli_m3::{BlameReport, ExplainSliceReport, PatchReceipt, PatchSpec, SimulateReport};
#[cfg(feature = "demos")]
use crate::eval_harness::EvalBenchReport;
use crate::ir::Program;
use crate::syntax::{CheckReport, SyntaxDiagnostic};
use crate::verify::VerificationReport;
use crate::worker::WorkerMessage;
use schemars::{JsonSchema, schema_for};
use serde::{Deserialize, Serialize};
use serde_json::{Map, Number, Value, json};
use std::collections::BTreeMap;

/// Structured error envelope emitted by `mneme fmt` on parse/invariant failure (exit code 2).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct FmtErrorReport {
    pub schema_version: String,
    pub ok: bool,
    pub diagnostics: Vec<SyntaxDiagnostic>,
}

/// Structured error envelope emitted by `mneme patch` on static validation failure (exit code 2).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct PatchErrorReport {
    pub schema_version: String,
    pub validated: bool,
    pub errors: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SchemaTarget {
    All,
    Program,
    Worker,
    Cli,
    Grammar,
}

impl SchemaTarget {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "all" => Ok(Self::All),
            "program" => Ok(Self::Program),
            "worker" => Ok(Self::Worker),
            "cli" => Ok(Self::Cli),
            "grammar" => Ok(Self::Grammar),
            other => Err(format!(
                "unknown schema target `{other}` (expected `all`, `program`, `worker`, `cli`, or `grammar`)"
            )),
        }
    }
}

fn bounded_schema<T: JsonSchema>() -> Value {
    let mut val = serde_json::to_value(schema_for!(T)).unwrap_or(Value::Null);
    inject_integer_bounds(&mut val);
    val
}

/// Recursively injects exact Draft 2020-12 `minimum` and `maximum` constraints for every
/// fixed-width Rust integer `format` emitted by `schemars` (closes P1-13!).
fn inject_integer_bounds(node: &mut Value) {
    match node {
        Value::Object(map) => {
            apply_int_bounds_to_object(map);
            for v in map.values_mut() {
                inject_integer_bounds(v);
            }
        }
        Value::Array(arr) => {
            for item in arr.iter_mut() {
                inject_integer_bounds(item);
            }
        }
        _ => {}
    }
}

fn is_integer_schema(map: &Map<String, Value>) -> bool {
    match map.get("type") {
        Some(Value::String(s)) => s == "integer",
        Some(Value::Array(arr)) => arr.iter().any(|v| v.as_str() == Some("integer")),
        _ => false,
    }
}

fn apply_int_bounds_to_object(map: &mut Map<String, Value>) {
    if !is_integer_schema(map) {
        return;
    }
    let Some(fmt) = map.get("format").and_then(Value::as_str).map(str::to_string) else {
        return;
    };
    let (min_val, max_val): (Option<Value>, Option<Value>) = match fmt.as_str() {
        "int8" => (
            Some(Value::Number(Number::from(i8::MIN))),
            Some(Value::Number(Number::from(i8::MAX))),
        ),
        "uint8" => (
            Some(Value::Number(Number::from(0u8))),
            Some(Value::Number(Number::from(u8::MAX))),
        ),
        "int16" => (
            Some(Value::Number(Number::from(i16::MIN))),
            Some(Value::Number(Number::from(i16::MAX))),
        ),
        "uint16" => (
            Some(Value::Number(Number::from(0u16))),
            Some(Value::Number(Number::from(u16::MAX))),
        ),
        "int32" => (
            Some(Value::Number(Number::from(i32::MIN))),
            Some(Value::Number(Number::from(i32::MAX))),
        ),
        "uint32" => (
            Some(Value::Number(Number::from(0u32))),
            Some(Value::Number(Number::from(u32::MAX))),
        ),
        "int64" => (
            Some(Value::Number(Number::from(i64::MIN))),
            Some(Value::Number(Number::from(i64::MAX))),
        ),
        "uint64" | "uint" => (
            Some(Value::Number(Number::from(0u64))),
            Some(Value::Number(Number::from(u64::MAX))),
        ),
        "int" => (
            Some(Value::Number(Number::from(i64::MIN))),
            Some(Value::Number(Number::from(i64::MAX))),
        ),
        _ => (None, None),
    };
    if let Some(min_v) = min_val {
        map.entry("minimum".to_string()).or_insert(min_v);
    }
    if let Some(max_v) = max_val {
        map.entry("maximum".to_string()).or_insert(max_v);
    }
}

pub fn export_schema(target: SchemaTarget) -> Value {
    match target {
        SchemaTarget::Program => bounded_schema::<Program>(),
        SchemaTarget::Worker => bounded_schema::<WorkerMessage>(),
        SchemaTarget::Cli => json!({
            "schema_version": "mneme.schema.cli.v1",
            "draft": "https://json-schema.org/draft/2020-12/schema",
            "contracts": cli_schemas(),
            "exit_codes": exit_code_contract(),
        }),
        SchemaTarget::Grammar => grammar_contract(),
        SchemaTarget::All => json!({
            "schema_version": "mneme.schema.v1",
            "draft": "https://json-schema.org/draft/2020-12/schema",
            "program": bounded_schema::<Program>(),
            "worker_message": bounded_schema::<WorkerMessage>(),
            "cli_contracts": cli_schemas(),
            "exit_codes": exit_code_contract(),
            "surface_grammar": grammar_contract(),
        }),
    }
}

fn cli_schemas() -> BTreeMap<&'static str, Value> {
    let mut m = BTreeMap::new();
    m.insert("mneme.check.v1", bounded_schema::<CheckReport>());
    m.insert("mneme.fmt.v1", bounded_schema::<FmtErrorReport>());
    m.insert("mneme.explain.v1", bounded_schema::<ExplainSliceReport>());
    m.insert("mneme.patch_spec.v1", bounded_schema::<PatchSpec>());
    m.insert("mneme.patch.v1", bounded_schema::<PatchReceipt>());
    m.insert(
        "mneme.source_patch_spec.v1",
        bounded_schema::<crate::syntax::SourcePatchSpec>(),
    );
    m.insert(
        "mneme.source_patch.v1",
        bounded_schema::<crate::syntax::SourcePatchReceipt>(),
    );
    m.insert("mneme.patch_error.v1", bounded_schema::<PatchErrorReport>());
    m.insert("mneme.verify.v1", bounded_schema::<VerificationReport>());
    m.insert("mneme.simulate.v1", bounded_schema::<SimulateReport>());
    m.insert("mneme.blame.v1", bounded_schema::<BlameReport>());
    #[cfg(feature = "worker-process")]
    m.insert("mneme.run.v1", bounded_schema::<crate::live::LiveRunReport>());
    #[cfg(feature = "worker-process")]
    m.insert("mneme.migrate.v1", bounded_schema::<crate::live::LiveMigrateReport>());
    #[cfg(feature = "demos")]
    m.insert("mneme.eval_bench.v1", bounded_schema::<EvalBenchReport>());
    m
}

fn exit_code_contract() -> Value {
    json!({
        "0": "Success / Upgrade verified / Check passed",
        "1": "CLI usage, I/O, DB, or runtime execution error",
        "2": "Static check failure / Format error / Patch validation failure / Verification REJECT",
        "3": "Verification requires migration (MIGRATE) or pinning (PIN)",
        "4": "CAS takeover conflict (`verify --apply-cas` snapshot stale against concurrent writer)"
    })
}

fn grammar_contract() -> Value {
    json!({
        "schema_version": "mneme.grammar.v1",
        "file_extension": ".mn",
        "limits": {
            "max_core_nesting_depth": crate::ir::MAX_IR_DEPTH,
            "max_pure_nesting_depth": crate::ir::MAX_PURE_DEPTH,
            "max_diagnostics": crate::syntax::parser::MAX_DIAGNOSTICS
        },
        "top_level_items": [
            "artifact \"<id>\";",
            "semantics <u32>;",
            "fuel <u64>;",
            "effect \"<id>\" <read_only|external_write> { version: <u32>, delivery: <no_auto_retry|auto_retry(max, backoff_ms)>, dedup: <none|idempotent_by(field, ttl_ms)|transactional(domain)>, reconcile: \"<q>\", compensate: \"<c>\" }",
            "retain_queries [\"<effect>\", ...];",
            "retain_evidence [\"<key>\", ...];",
            "retain_aggregate <true|false>;",
            "pure fn <lowercase_ident>(<params>) { <pure_expr> }",
            "workflow <ident>(<params>) { <core_stmts> }",
            "on_late_event(<ev>, <op_ref>) { <core_stmts> }",
            "on_unknown_recovery(<ev>, <op_ref>) { <core_stmts> }",
            "frozen_vow \"<id>\" { safety <template>; commitment <cancel_any|state_machine|coupled_invariant>(...); }"
        ],
        "frozen_vow_commitments": [
            "commitment cancel_any(\"<effect>\", \"<compensate>\", [\"<key>\", ...]);",
            "commitment state_machine(\"<effect>\", [\"<state1>\", \"<state2>\", ...], [\"<key>\", ...]);",
            "commitment coupled_invariant(\"<lhs_effect>\", \"<lhs_state>\", \"<rhs_effect>\", \"<rhs_state>\", [\"<key>\", ...]);"
        ],
        "core_statements": [
            "let <ident|_> = <pure_expr>;",
            "try <ident|_> = <pure_expr>;",
            "perform @<site> \"<effect>\"(<key_expr>, <input_expr>) -> <ident|_>;",
            "obligation @<site> <settle(op)|reconcile(op, \"q\")|compensate(op, \"c\", key, input)|escalate(op, \"q\", reason)> -> <ident|_>;",
            "race @<site> { <core_stmts> } | { <core_stmts> } -> (<winner>, <pending_refs>);",
            "if <pure_expr> { <core_stmts> } else { <core_stmts> }",
            "match <pure_expr> { <pat> => <stmt_or_block> ... }",
            "return <pure_expr>;"
        ],
        "operator_precedence_high_to_low": [
            "Postfix field access: `.field`",
            "Prefix unary: `!`, `-`",
            "Additive (left-assoc): `+`, `-`",
            "Comparison/Equality (left-assoc): `==`, `!=`, `>`, `<`",
            "Logical AND (left-assoc): `&&`",
            "Logical OR (left-assoc): `||`"
        ],
        "lsp_methods": [
            "textDocument/didOpen",
            "textDocument/didChange",
            "textDocument/didSave",
            "textDocument/didClose",
            "textDocument/publishDiagnostics",
            "textDocument/hover",
            "textDocument/definition",
            "textDocument/documentSymbol",
            "textDocument/formatting",
            "textDocument/codeAction",
            "mneme/verifyTakeover"
        ]
    })
}
