//! Mneme M4 `.mn` Surface Syntax:
//! - `kinds`: `SyntaxKind` & `rowan 0.17` `MnemeLang` lossless CST language
//! - `lexer`: zero-allocation lossless byte-preserving lexer
//! - `parser`: hand-written Recursive Descent + Pratt parser with error recovery
//! - `lower`: CST -> typed `crate::ir::Program` lowering with exact `line:col` diagnostics
//! - `fmt`: canonical idempotent formatter (`mneme fmt`) preserving comments

pub mod fmt;
pub mod kinds;
pub mod lexer;
pub mod lower;
pub mod parser;
pub mod patch;

pub use fmt::format_mneme;
pub use kinds::{MnemeLang, SyntaxKind, SyntaxNode, SyntaxToken};
pub use parser::{ParseOutput, SyntaxDiagnostic, parse};
pub use patch::{SourcePatchOp, SourcePatchReceipt, SourcePatchSpec, apply_source_patch};

use crate::ir::Program;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::Path;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct CheckReport {
    pub schema_version: String,
    pub ok: bool,
    pub artifact_id: Option<String>,
    pub content_hash: Option<String>,
    pub diagnostics: Vec<SyntaxDiagnostic>,
    pub static_validation_errors: Vec<String>,
}

/// Compile `.mn` source text -> lossless CST -> `Program` + `Program::static_validate()`.
pub fn compile_mneme(src: &str) -> Result<Program, Box<CheckReport>> {
    let parsed = parse(src);
    if !parsed.errors.is_empty() {
        return Err(Box::new(CheckReport {
            schema_version: "mneme.check.v1".to_string(),
            ok: false,
            artifact_id: None,
            content_hash: None,
            diagnostics: parsed.errors,
            static_validation_errors: Vec::new(),
        }));
    }
    let prog = match lower::lower_source_file(src, &parsed.root) {
        Ok(p) => p,
        Err(diagnostics) => {
            return Err(Box::new(CheckReport {
                schema_version: "mneme.check.v1".to_string(),
                ok: false,
                artifact_id: None,
                content_hash: None,
                diagnostics,
                static_validation_errors: Vec::new(),
            }));
        }
    };
    if let Err(static_errors) = prog.static_validate() {
        return Err(Box::new(CheckReport {
            schema_version: "mneme.check.v1".to_string(),
            ok: false,
            artifact_id: Some(prog.artifact_id.0.clone()),
            content_hash: Some(prog.content_hash()),
            diagnostics: Vec::new(),
            static_validation_errors: static_errors,
        }));
    }
    Ok(prog)
}

pub fn check_mneme(src: &str) -> CheckReport {
    match compile_mneme(src) {
        Ok(prog) => CheckReport {
            schema_version: "mneme.check.v1".to_string(),
            ok: true,
            artifact_id: Some(prog.artifact_id.0.clone()),
            content_hash: Some(prog.content_hash()),
            diagnostics: Vec::new(),
            static_validation_errors: Vec::new(),
        },
        Err(report) => *report,
    }
}

/// Load a `Program` transparently from EITHER a `.mn` source file OR a `.json` CoreIR artifact!
pub fn load_program_auto(path: impl AsRef<Path>) -> Result<Program, String> {
    let p = path.as_ref();
    let raw = fs::read_to_string(p).map_err(|e| format!("read `{}`: {e}", p.display()))?;
    let is_mn = p
        .extension()
        .and_then(|s| s.to_str())
        .is_some_and(|ext| ext.eq_ignore_ascii_case("mn"));
    if is_mn {
        compile_mneme(&raw).map_err(|rep| {
            serde_json::to_string_pretty(&rep).unwrap_or_else(|_| format!("{rep:?}"))
        })
    } else {
        serde_json::from_str::<Program>(&raw)
            .map_err(|e| format!("parse program JSON `{}`: {e}", p.display()))
    }
}
