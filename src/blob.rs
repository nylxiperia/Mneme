//! Content-addressed immutable BlobStore & BlobRef (Final Audit-Hardened: closes P0-9).
//! - Strict 64-char lowercase hex BLAKE3 validation before ANY filesystem access.
//! - Rejects symlinks on root directory, `pins.json`, temp files, and `.blob` targets.
//! - Uses kernel `std::fs::File::lock()` + disk reload on every pin/unpin/delete so multiple
//!   `BlobStore` instances on the same directory NEVER observe stale pins or delete pinned blobs.

use crate::ir::Val;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize, JsonSchema)]
pub struct BlobRef {
    pub blake3: String,
    pub len_bytes: u64,
    pub encoding: String,
    pub retention_ms: u64,
}

impl BlobRef {
    pub fn to_val(&self) -> Val {
        Val::record([
            ("$blob_ref", Val::Bool(true)),
            ("blake3", Val::Str(self.blake3.clone())),
            ("len_bytes", Val::Int(self.len_bytes.min(i64::MAX as u64) as i64)),
            ("encoding", Val::Str(self.encoding.clone())),
            (
                "retention_ms",
                Val::Int(self.retention_ms.min(i64::MAX as u64) as i64),
            ),
        ])
    }

    pub fn from_val(v: &Val) -> Option<Self> {
        if v.get_field("$blob_ref").and_then(Val::as_bool) == Some(true) {
            let blake3 = v.get_field("blake3")?.as_str()?.to_string();
            let len_bytes = u64::try_from(v.get_field("len_bytes")?.as_int()?).ok()?;
            let encoding = v.get_field("encoding")?.as_str()?.to_string();
            let retention_ms = u64::try_from(v.get_field("retention_ms")?.as_int()?).ok()?;
            return Some(Self {
                blake3,
                len_bytes,
                encoding,
                retention_ms,
            });
        }
        // Backwards-compatible reader for legacy `spill_and_pin_if_large` handles (`blob_blake3`).
        let blake3 = v.get_field("blob_blake3")?.as_str()?.to_string();
        let len_bytes = u64::try_from(v.get_field("len_bytes")?.as_int()?).ok()?;
        let encoding = v.get_field("encoding")?.as_str()?.to_string();
        let retention_ms = match v.get_field("retention_ms") {
            Some(rv) => u64::try_from(rv.as_int()?).ok()?,
            None => 0,
        };
        Some(Self {
            blake3,
            len_bytes,
            encoding,
            retention_ms,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BlobError {
    Io(String),
    InvalidHash(String),
    NotFound(String),
    IntegrityMismatch {
        expected: String,
        actual: String,
    },
    PinnedByObligations(Vec<String>),
}

impl std::fmt::Display for BlobError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            BlobError::Io(m) => write!(f, "blob I/O error: {m}"),
            BlobError::InvalidHash(m) => write!(f, "invalid blob hash: {m}"),
            BlobError::NotFound(h) => write!(f, "blob not found: {h}"),
            BlobError::IntegrityMismatch { expected, actual } => {
                write!(f, "blob integrity mismatch: expected {expected}, got {actual}")
            }
            BlobError::PinnedByObligations(ops) => {
                write!(f, "blob pinned by {} obligation(s)", ops.len())
            }
        }
    }
}

impl std::error::Error for BlobError {}

/// Strictly validates canonical 64-char lowercase hex BLAKE3 digest (prevents path traversal!).
pub fn validate_blake3_hex(hash: &str) -> Result<(), BlobError> {
    if hash.len() == 64 && hash.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        Ok(())
    } else {
        Err(BlobError::InvalidHash(format!(
            "invalid BLAKE3 hex digest `{hash}`"
        )))
    }
}

fn ensure_not_symlink(path: &Path) -> Result<(), BlobError> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(BlobError::InvalidHash(format!(
                    "refusing to follow symlink `{}`",
                    path.display()
                )));
            }
            Ok(())
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(BlobError::Io(e.to_string())),
    }
}

fn ensure_dir_safe(root: &Path) -> Result<(), BlobError> {
    let meta = fs::symlink_metadata(root).map_err(|e| BlobError::Io(e.to_string()))?;
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return Err(BlobError::InvalidHash(format!(
            "blob root `{}` must be a real directory (not a symlink)",
            root.display()
        )));
    }
    Ok(())
}

struct DirLockGuard {
    _file: fs::File,
}

/// OS-kernel-enforced exclusive directory lock via `std::fs::File::lock()` (stabilized in Rust 1.89).
/// Automatically released by the OS kernel even on abrupt process crash — zero stale lock files (closes P0-9!).
fn acquire_dir_lock(root: &Path) -> Result<DirLockGuard, BlobError> {
    ensure_dir_safe(root)?;
    let lock_path = root.join(".pins.lock");
    ensure_not_symlink(&lock_path)?;
    let file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(&lock_path)
        .map_err(|e| BlobError::Io(format!("open blob lock: {e}")))?;
    file.lock()
        .map_err(|e| BlobError::Io(format!("lock blob dir: {e}")))?;
    Ok(DirLockGuard { _file: file })
}

fn load_pins_file(root: &Path) -> Result<BTreeMap<String, BTreeSet<String>>, BlobError> {
    let pins_path = root.join("pins.json");
    match fs::symlink_metadata(&pins_path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.is_file() {
                return Err(BlobError::InvalidHash(
                    "pins.json must be a regular file (not a symlink)".to_string(),
                ));
            }
            let raw = fs::read_to_string(&pins_path).map_err(|e| BlobError::Io(e.to_string()))?;
            serde_json::from_str(&raw).map_err(|e| BlobError::Io(e.to_string()))
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(BTreeMap::new()),
        Err(e) => Err(BlobError::Io(e.to_string())),
    }
}

fn atomic_write_safe(root: &Path, dst: &Path, bytes: &[u8], prefix: &str) -> Result<(), BlobError> {
    ensure_dir_safe(root)?;
    ensure_not_symlink(dst)?;
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = root.join(format!("{prefix}.tmp.{}.{seq}", std::process::id()));
    ensure_not_symlink(&tmp)?;
    let mut f = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&tmp)
        .map_err(|e| BlobError::Io(e.to_string()))?;
    f.write_all(bytes).map_err(|e| BlobError::Io(e.to_string()))?;
    f.sync_all().map_err(|e| BlobError::Io(e.to_string()))?;
    drop(f);
    fs::rename(&tmp, dst).map_err(|e| {
        let _ = fs::remove_file(&tmp);
        BlobError::Io(e.to_string())
    })?;
    Ok(())
}

pub enum BlobStore {
    Memory {
        data: BTreeMap<String, Vec<u8>>,
        pins: BTreeMap<String, BTreeSet<String>>,
    },
    Dir {
        root: PathBuf,
    },
}

impl BlobStore {
    pub fn in_memory() -> Self {
        BlobStore::Memory {
            data: BTreeMap::new(),
            pins: BTreeMap::new(),
        }
    }

    pub fn open_dir(root: impl AsRef<Path>) -> Result<Self, BlobError> {
        let root = root.as_ref().to_path_buf();
        fs::create_dir_all(&root).map_err(|e| BlobError::Io(e.to_string()))?;
        ensure_dir_safe(&root)?;
        let _guard = acquire_dir_lock(&root)?;
        let _ = load_pins_file(&root)?;
        Ok(BlobStore::Dir { root })
    }

    pub fn put(
        &mut self,
        bytes: &[u8],
        encoding: impl Into<String>,
        retention_ms: u64,
    ) -> Result<BlobRef, BlobError> {
        let hash = blake3::hash(bytes).to_hex().to_string();
        match self {
            BlobStore::Memory { data, .. } => {
                data.entry(hash.clone()).or_insert_with(|| bytes.to_vec());
            }
            BlobStore::Dir { root } => {
                let _guard = acquire_dir_lock(root)?;
                let p = root.join(format!("{hash}.blob"));
                ensure_not_symlink(&p)?;
                match fs::symlink_metadata(&p) {
                    Ok(_) => {}
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                        atomic_write_safe(root, &p, bytes, &hash)?;
                    }
                    Err(e) => return Err(BlobError::Io(e.to_string())),
                }
            }
        }
        Ok(BlobRef {
            blake3: hash,
            len_bytes: bytes.len() as u64,
            encoding: encoding.into(),
            retention_ms,
        })
    }

    /// Atomically write a blob AND pin it to `op_key` under ONE exclusive directory lock
    /// so no concurrent `try_delete` can delete the blob between `put` and `pin` (closes P0-9!).
    pub fn put_and_pin(
        &mut self,
        bytes: &[u8],
        encoding: impl Into<String>,
        retention_ms: u64,
        op_key: &str,
    ) -> Result<BlobRef, BlobError> {
        let hash = blake3::hash(bytes).to_hex().to_string();
        match self {
            BlobStore::Memory { data, pins } => {
                data.entry(hash.clone()).or_insert_with(|| bytes.to_vec());
                pins.entry(hash.clone())
                    .or_default()
                    .insert(op_key.to_string());
            }
            BlobStore::Dir { root } => {
                let _guard = acquire_dir_lock(root)?;
                let p = root.join(format!("{hash}.blob"));
                ensure_not_symlink(&p)?;
                match fs::symlink_metadata(&p) {
                    Ok(_) => {}
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                        atomic_write_safe(root, &p, bytes, &hash)?;
                    }
                    Err(e) => return Err(BlobError::Io(e.to_string())),
                }
                let mut disk_pins = load_pins_file(root)?;
                disk_pins
                    .entry(hash.clone())
                    .or_default()
                    .insert(op_key.to_string());
                let raw = serde_json::to_vec_pretty(&disk_pins)
                    .map_err(|e| BlobError::Io(e.to_string()))?;
                atomic_write_safe(root, &root.join("pins.json"), &raw, "pins.json")?;
            }
        }
        Ok(BlobRef {
            blake3: hash,
            len_bytes: bytes.len() as u64,
            encoding: encoding.into(),
            retention_ms,
        })
    }

    /// Atomically spill a large value AND pin it to `op_key` in one critical section (closes P0-9!).
    pub fn spill_and_pin_if_large(
        &mut self,
        val: &Val,
        max_inline_bytes: usize,
        retention_ms: u64,
        op_key: &str,
    ) -> Result<(Val, Option<BlobRef>), BlobError> {
        let raw = serde_json::to_vec(val).map_err(|e| BlobError::Io(e.to_string()))?;
        if raw.len() <= max_inline_bytes {
            return Ok((val.clone(), None));
        }
        let bref = self.put_and_pin(&raw, "application/json+mneme-val", retention_ms, op_key)?;
        Ok((bref.to_val(), Some(bref)))
    }

    pub fn get(&self, bref: &BlobRef) -> Result<Vec<u8>, BlobError> {
        validate_blake3_hex(&bref.blake3)?;
        let raw = match self {
            BlobStore::Memory { data, .. } => data
                .get(&bref.blake3)
                .cloned()
                .ok_or_else(|| BlobError::NotFound(bref.blake3.clone()))?,
            BlobStore::Dir { root } => {
                ensure_dir_safe(root)?;
                let p = root.join(format!("{}.blob", bref.blake3));
                let meta = match fs::symlink_metadata(&p) {
                    Ok(m) => m,
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                        return Err(BlobError::NotFound(bref.blake3.clone()));
                    }
                    Err(e) => return Err(BlobError::Io(e.to_string())),
                };
                if meta.file_type().is_symlink() || !meta.is_file() {
                    return Err(BlobError::InvalidHash(
                        "refusing to follow symlink or non-file blob".to_string(),
                    ));
                }
                fs::read(&p).map_err(|e| BlobError::Io(e.to_string()))?
            }
        };
        let actual = blake3::hash(&raw).to_hex().to_string();
        if actual != bref.blake3 {
            return Err(BlobError::IntegrityMismatch {
                expected: bref.blake3.clone(),
                actual,
            });
        }
        Ok(raw)
    }

    pub fn pin_to_obligation(&mut self, blob_hash: &str, op_key: &str) -> Result<(), BlobError> {
        validate_blake3_hex(blob_hash)?;
        match self {
            BlobStore::Memory { data, pins } => {
                if !data.contains_key(blob_hash) {
                    return Err(BlobError::NotFound(blob_hash.to_string()));
                }
                pins.entry(blob_hash.to_string())
                    .or_default()
                    .insert(op_key.to_string());
                Ok(())
            }
            BlobStore::Dir { root } => {
                let _guard = acquire_dir_lock(root)?;
                let blob_path = root.join(format!("{blob_hash}.blob"));
                let meta = match fs::symlink_metadata(&blob_path) {
                    Ok(m) => m,
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                        return Err(BlobError::NotFound(blob_hash.to_string()));
                    }
                    Err(e) => return Err(BlobError::Io(e.to_string())),
                };
                if meta.file_type().is_symlink() || !meta.is_file() {
                    return Err(BlobError::InvalidHash(
                        "refusing to pin symlink or non-file blob".to_string(),
                    ));
                }
                let mut disk_pins = load_pins_file(root)?;
                disk_pins
                    .entry(blob_hash.to_string())
                    .or_default()
                    .insert(op_key.to_string());
                let raw = serde_json::to_vec_pretty(&disk_pins)
                    .map_err(|e| BlobError::Io(e.to_string()))?;
                atomic_write_safe(root, &root.join("pins.json"), &raw, "pins.json")?;
                Ok(())
            }
        }
    }

    pub fn unpin_obligation(&mut self, blob_hash: &str, op_key: &str) -> Result<(), BlobError> {
        validate_blake3_hex(blob_hash)?;
        match self {
            BlobStore::Memory { pins, .. } => {
                if let Some(set) = pins.get_mut(blob_hash) {
                    set.remove(op_key);
                    if set.is_empty() {
                        pins.remove(blob_hash);
                    }
                }
                Ok(())
            }
            BlobStore::Dir { root } => {
                let _guard = acquire_dir_lock(root)?;
                let mut disk_pins = load_pins_file(root)?;
                if let Some(set) = disk_pins.get_mut(blob_hash) {
                    set.remove(op_key);
                    if set.is_empty() {
                        disk_pins.remove(blob_hash);
                    }
                }
                let raw = serde_json::to_vec_pretty(&disk_pins)
                    .map_err(|e| BlobError::Io(e.to_string()))?;
                atomic_write_safe(root, &root.join("pins.json"), &raw, "pins.json")?;
                Ok(())
            }
        }
    }

    pub fn try_delete(&mut self, blob_hash: &str) -> Result<bool, BlobError> {
        validate_blake3_hex(blob_hash)?;
        match self {
            BlobStore::Memory { data, pins } => {
                if let Some(holders) = pins.get(blob_hash)
                    && !holders.is_empty()
                {
                    return Err(BlobError::PinnedByObligations(
                        holders.iter().cloned().collect(),
                    ));
                }
                Ok(data.remove(blob_hash).is_some())
            }
            BlobStore::Dir { root } => {
                // Reload authoritative pins.json under lock BEFORE deleting so another instance's
                // concurrent pin is NEVER bypassed (closes P0-9!).
                let _guard = acquire_dir_lock(root)?;
                let disk_pins = load_pins_file(root)?;
                if let Some(holders) = disk_pins.get(blob_hash)
                    && !holders.is_empty()
                {
                    return Err(BlobError::PinnedByObligations(
                        holders.iter().cloned().collect(),
                    ));
                }
                let p = root.join(format!("{blob_hash}.blob"));
                match fs::symlink_metadata(&p) {
                    Ok(meta) => {
                        if meta.file_type().is_symlink() || !meta.is_file() {
                            return Err(BlobError::InvalidHash(
                                "refusing to delete symlink or non-file".to_string(),
                            ));
                        }
                        fs::remove_file(&p).map_err(|e| BlobError::Io(e.to_string()))?;
                        Ok(true)
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
                    Err(e) => Err(BlobError::Io(e.to_string())),
                }
            }
        }
    }

    pub fn spill_if_large(
        &mut self,
        val: &Val,
        max_inline_bytes: usize,
        retention_ms: u64,
    ) -> Result<(Val, Option<BlobRef>), BlobError> {
        let raw = serde_json::to_vec(val).map_err(|e| BlobError::Io(e.to_string()))?;
        if raw.len() <= max_inline_bytes {
            return Ok((val.clone(), None));
        }
        let bref = self.put(&raw, "application/json+mneme-val", retention_ms)?;
        Ok((bref.to_val(), Some(bref)))
    }
}
