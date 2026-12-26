#![allow(dead_code)]

use std::path::Path;
use std::process::Command;

/// Discover a Python >= 3.10 interpreter across Linux/macOS (`python3`) and Windows (`python`).
pub fn probe_python_runtime() -> Option<String> {
    for candidate in ["python3", "python"] {
        let ok = Command::new(candidate)
            .args([
                "-c",
                "import sys; sys.exit(0 if sys.version_info >= (3, 10) else 1)",
            ])
            .output()
            .is_ok_and(|o| o.status.success());
        if ok {
            return Some(candidate.to_string());
        }
    }
    None
}

/// Discover TypeScript-capable runtimes (Bun and/or Node 22.18+ with native type-stripping).
pub fn probe_ts_runtimes() -> Vec<String> {
    let mut found = Vec::new();
    for rt in ["bun", "node"] {
        if Command::new(rt)
            .args(["-e", "const x: number = 1; if (x !== 1) process.exit(1);"])
            .output()
            .is_ok_and(|o| o.status.success())
        {
            found.push(rt.to_string());
        }
    }
    found
}

/// Convert an absolute filesystem path to a standards-compliant `file://` URL so BOTH Bun and
/// Node ESM imports succeed across Windows (`file:///C:/...`) and Unix (`file:///...`).
pub fn path_to_file_url(path: &Path) -> String {
    let canon = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let raw = canon.to_string_lossy();
    let stripped = raw.strip_prefix(r"\\?\").unwrap_or(&raw);
    let slashed = stripped.replace('\\', "/");
    let encoded = slashed.replace(' ', "%20");
    if encoded.starts_with('/') {
        format!("file://{encoded}")
    } else {
        format!("file:///{encoded}")
    }
}
