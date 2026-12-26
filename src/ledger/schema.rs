//! SQLite WAL schema initialization, connection lifecycle, instance creation, cloning, and list queries.

use crate::ir::{ArtifactId, FrozenVow, Program, Val};
use crate::ledger::cas::{
    compute_obligations_hash, get_instance_conn, list_approvals_conn, list_events_conn,
    list_obligations_conn, list_outbox_conn, list_streams_conn,
};
use crate::ledger::outbox::append_event_tx;
use crate::ledger::types::{
    ApprovalRow, InstanceRow, JournalEvent, JournalEventType, LedgerError, ObligationRecord,
    OutboxRow, SnapshotBundle, StreamRow,
};
use rusqlite::{Connection, OptionalExtension, TransactionBehavior, params};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

static LEDGER_ID_SEQ: AtomicU64 = AtomicU64::new(1);

/// Append `"-wal"` directly to the raw native `OsString` without lossy UTF-8 `.display()`
/// conversion so non-UTF-8 Unix filenames preserve exact bytes and never silently omit a live WAL (P0-09!).
fn append_wal_suffix(p: &Path) -> PathBuf {
    let mut os = p.as_os_str().to_os_string();
    os.push("-wal");
    PathBuf::from(os)
}

/// Read an optional sidecar file distinguishing true `NotFound` (`Ok(None)`) from permission/I/O
/// failures (`Err(...)`, fail-closed!) so an inaccessible WAL is NEVER treated as absent (P0-09!).
fn read_optional_file_bytes(p: &Path) -> Result<Option<Vec<u8>>, LedgerError> {
    match std::fs::read(p) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(LedgerError::Sql(format!("read `{}`: {e}", p.display()))),
    }
}

fn hash_file_streaming(p: &Path) -> Result<Option<[u8; 32]>, LedgerError> {
    match std::fs::File::open(p) {
        Ok(mut f) => {
            let mut hasher = blake3::Hasher::new();
            hasher
                .update_reader(&mut f)
                .map_err(|e| LedgerError::Sql(format!("hash `{}`: {e}", p.display())))?;
            Ok(Some(*hasher.finalize().as_bytes()))
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(LedgerError::Sql(format!("open `{}`: {e}", p.display()))),
    }
}

pub struct Ledger {
    pub(super) conn: Connection,
    pub(super) ledger_id: String,
}

impl Ledger {
    pub fn ledger_id(&self) -> &str {
        &self.ledger_id
    }

    pub fn open_in_memory() -> Result<Self, LedgerError> {
        let conn = Connection::open_in_memory()?;
        Self::init(conn)
    }

    pub fn open_file(path: &Path) -> Result<Self, LedgerError> {
        let conn = Connection::open(path)?;
        conn.busy_timeout(Duration::from_millis(5_000))?;
        conn.pragma_update(None, "journal_mode", "WAL")?;
        conn.pragma_update(None, "synchronous", "FULL")?;
        Self::init(conn)
    }

    /// Open an EXISTING initialized Mneme SQLite ledger with ZERO filesystem mutation in the
    /// ledger's directory and cryptographic snapshot consistency verification (closes P0-09!).
    /// - Refuses symlinked ledger files (eliminates Windows `GetFullPathNameW` vs Unix `realpath`
    ///   symlink WAL-naming divergence so a live `-wal` can NEVER be silently omitted!).
    /// - Never opens `path` with SQLite directly (guarantees ZERO `-wal`/`-shm` creation).
    /// - Explicitly distinguishes `NotFound` from I/O/permission errors on `-wal` (fail-closed!).
    /// - Verifies 256-bit BLAKE3 content-hash stability of BOTH main DB and `-wal` before & after
    ///   capture, stages to an exclusively-created temp dir, restores into `:memory:`, and runs
    ///   `PRAGMA quick_check(1)`.
    pub fn open_existing_read_only(path: &Path) -> Result<Self, LedgerError> {
        let sym_meta = std::fs::symlink_metadata(path).map_err(|e| {
            LedgerError::Sql(format!(
                "ledger file does not exist or cannot be stat'd `{}`: {e}",
                path.display()
            ))
        })?;
        if sym_meta.file_type().is_symlink() {
            return Err(LedgerError::Sql(format!(
                "refusing to open symlinked ledger file `{}`; pass the canonical database path",
                path.display()
            )));
        }
        if !sym_meta.is_file() {
            return Err(LedgerError::Sql(format!(
                "ledger path is not a regular file: {}",
                path.display()
            )));
        }
        // Derive BOTH lexical absolute path (Windows `GetFullPathNameW`) and canonical path (Unix `realpath`).
        // If parent directory symlinks cause them to point at different `-wal` paths and both/mismatched
        // WAL sidecars exist, fail closed rather than risking an omitted WAL!
        let abs_db = std::path::absolute(path)
            .map_err(|e| LedgerError::Sql(format!("resolve absolute `{}`: {e}", path.display())))?;
        let canonical_db = std::fs::canonicalize(path)
            .map_err(|e| LedgerError::Sql(format!("canonicalize `{}`: {e}", path.display())))?;
        #[cfg(windows)]
        let primary_db = abs_db.clone();
        #[cfg(not(windows))]
        let primary_db = canonical_db.clone();

        let alt_db = if cfg!(windows) {
            &canonical_db
        } else {
            &abs_db
        };
        let wal_path = append_wal_suffix(&primary_db);
        let alt_wal_path = append_wal_suffix(alt_db);
        let mut snapshot_conn: Option<Connection> = None;
        let mut last_err = String::new();
        let mut saw_conflict = false;

        for attempt in 0..5u32 {
            let db_bytes = std::fs::read(&primary_db).map_err(|e| {
                LedgerError::Sql(format!("read ledger `{}`: {e}", primary_db.display()))
            })?;
            let wal_bytes = read_optional_file_bytes(&wal_path)?;
            if alt_wal_path != wal_path {
                let alt_wal = read_optional_file_bytes(&alt_wal_path)?;
                if alt_wal.is_some() && wal_bytes != alt_wal {
                    return Err(LedgerError::Sql(format!(
                        "ambiguous WAL sidecar across symlinked path (`{}` vs `{}`); pass canonical path",
                        wal_path.display(),
                        alt_wal_path.display()
                    )));
                }
            }
            let pre_db_hash = *blake3::hash(&db_bytes).as_bytes();
            let pre_wal_hash = wal_bytes.as_deref().map(|b| *blake3::hash(b).as_bytes());

            // Cryptographic post-read stability check (streaming BLAKE3: zero duplicate full-file RAM buffer!).
            let post_db_hash = hash_file_streaming(&primary_db)?.ok_or_else(|| {
                LedgerError::Sql(format!(
                    "ledger disappeared during snapshot `{}`",
                    primary_db.display()
                ))
            })?;
            let post_wal_hash = hash_file_streaming(&wal_path)?;
            if pre_db_hash != post_db_hash || pre_wal_hash != post_wal_hash {
                saw_conflict = true;
                last_err =
                    "concurrent ledger write/checkpoint detected (BLAKE3 digest changed during snapshot)"
                        .to_string();
                std::thread::sleep(Duration::from_millis(10 * u64::from(attempt + 1)));
                continue;
            }

            let nanos = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0);
            let seq = LEDGER_ID_SEQ.fetch_add(1, Ordering::Relaxed);
            let scratch_dir = std::env::temp_dir().join(format!(
                "mneme_ro_snap_{}_{nanos}_{seq}_{attempt}",
                std::process::id()
            ));
            // Atomic exclusive directory creation (never deletes pre-existing dirs!).
            if let Err(e) = std::fs::create_dir(&scratch_dir) {
                last_err = format!("create exclusive scratch dir: {e}");
                continue;
            }
            let tmp_db = scratch_dir.join("ledger.db");
            let tmp_wal = scratch_dir.join("ledger.db-wal");
            let write_res = std::fs::write(&tmp_db, &db_bytes).and_then(|()| {
                if let Some(ref wb) = wal_bytes {
                    std::fs::write(&tmp_wal, wb)
                } else {
                    Ok(())
                }
            });
            if let Err(e) = write_res {
                let _ = std::fs::remove_dir_all(&scratch_dir);
                last_err = format!("stage snapshot copy: {e}");
                continue;
            }
            let backup_res = (|| -> Result<Connection, LedgerError> {
                let src_conn = Connection::open(&tmp_db)?;
                let mut mem_conn = Connection::open_in_memory()?;
                {
                    let backup = rusqlite::backup::Backup::new(&src_conn, &mut mem_conn)?;
                    backup.run_to_completion(128, Duration::from_millis(0), None)?;
                }
                let integrity: String =
                    mem_conn.query_row("PRAGMA quick_check(1)", [], |r| r.get(0))?;
                if integrity != "ok" {
                    return Err(LedgerError::Sql(format!(
                        "snapshot SQLite integrity check failed: {integrity}"
                    )));
                }
                Ok(mem_conn)
            })();
            let _ = std::fs::remove_dir_all(&scratch_dir);
            match backup_res {
                Ok(c) => {
                    snapshot_conn = Some(c);
                    break;
                }
                Err(e) => {
                    last_err = format!("{e:?}");
                }
            }
        }
        let conn = match snapshot_conn {
            Some(c) => c,
            None if saw_conflict => return Err(LedgerError::SnapshotConflict(last_err)),
            None => {
                return Err(LedgerError::Sql(format!(
                    "failed to capture consistent read-only ledger snapshot: {last_err}"
                )));
            }
        };
        conn.busy_timeout(Duration::from_millis(5_000))?;
        conn.pragma_update(None, "foreign_keys", "ON")?;
        conn.pragma_update(None, "query_only", "ON")?;
        for table in [
            "ledger_meta",
            "instances",
            "journal_events",
            "outbox",
            "obligations",
            "approvals",
            "streams",
        ] {
            let exists: Option<String> = conn
                .query_row(
                    "SELECT name FROM sqlite_master WHERE type = 'table' AND name = ?1",
                    params![table],
                    |r| r.get(0),
                )
                .optional()?;
            if exists.is_none() {
                return Err(LedgerError::Sql(format!(
                    "database `{}` is not an initialized Mneme ledger (missing table `{table}`)",
                    path.display()
                )));
            }
        }
        let ledger_id: String = conn
            .query_row(
                "SELECT value FROM ledger_meta WHERE key = 'ledger_id'",
                [],
                |r| r.get(0),
            )
            .optional()?
            .ok_or_else(|| {
                LedgerError::Sql(format!(
                    "database `{}` is missing `ledger_id` in `ledger_meta`",
                    path.display()
                ))
            })?;
        if ledger_id.trim().is_empty() {
            return Err(LedgerError::Sql(format!(
                "database `{}` has an empty `ledger_id` in `ledger_meta`",
                path.display()
            )));
        }
        Ok(Self { conn, ledger_id })
    }

    pub fn checkpoint_truncate(&mut self) -> Result<(), LedgerError> {
        self.conn
            .execute_batch("PRAGMA wal_checkpoint(TRUNCATE);")?;
        Ok(())
    }

    fn init(conn: Connection) -> Result<Self, LedgerError> {
        conn.pragma_update(None, "foreign_keys", "ON")?;
        conn.execute_batch(
            "
            CREATE TABLE IF NOT EXISTS ledger_meta (
                key TEXT PRIMARY KEY,
                value TEXT NOT NULL
            );

            CREATE TABLE IF NOT EXISTS instances (
                instance_id TEXT PRIMARY KEY,
                artifact_id TEXT NOT NULL,
                artifact_content_hash TEXT NOT NULL,
                fencing_epoch INTEGER NOT NULL,
                journal_seq INTEGER NOT NULL,
                next_attempt_seq INTEGER NOT NULL,
                obligation_state_hash TEXT NOT NULL,
                cumulative_vow_json TEXT NOT NULL,
                cumulative_vow_hash TEXT NOT NULL,
                status TEXT NOT NULL
            );

            CREATE TABLE IF NOT EXISTS journal_events (
                instance_id TEXT NOT NULL,
                seq INTEGER NOT NULL,
                attempt_id TEXT,
                operation_id_json TEXT,
                effect_id TEXT,
                event_type_json TEXT NOT NULL,
                input_digest TEXT,
                payload_json TEXT NOT NULL,
                emitter_epoch INTEGER NOT NULL,
                timestamp_ms INTEGER NOT NULL,
                PRIMARY KEY (instance_id, seq)
            );

            CREATE INDEX IF NOT EXISTS idx_journal_inst_evidence
                ON journal_events(instance_id, seq)
                WHERE event_type_json IN (
                    '\"ReceiptCommitted\"',
                    '\"ReceiptConflict\"',
                    '\"PreFetchedEvidence\"',
                    '\"ReadOnlyRecorded\"',
                    '\"ApprovalResolved\"'
                );

            CREATE INDEX IF NOT EXISTS idx_journal_inst_op
                ON journal_events(instance_id, operation_id_json, seq)
                WHERE operation_id_json IS NOT NULL;

            CREATE TABLE IF NOT EXISTS obligations (
                instance_id TEXT NOT NULL,
                op_key TEXT NOT NULL,
                operation_id_json TEXT NOT NULL,
                effect_id TEXT NOT NULL,
                contract_ver INTEGER NOT NULL,
                parent_op_key TEXT,
                state_json TEXT NOT NULL,
                external_status_json TEXT NOT NULL,
                input_digest TEXT NOT NULL,
                dedup_key TEXT,
                dedup_expires_ms INTEGER,
                last_attempt_id TEXT,
                created_ms INTEGER NOT NULL,
                updated_seq INTEGER NOT NULL,
                PRIMARY KEY (instance_id, op_key)
            );

            CREATE UNIQUE INDEX IF NOT EXISTS idx_unique_comp_child
                ON obligations(instance_id, parent_op_key)
                WHERE parent_op_key IS NOT NULL;

            CREATE TABLE IF NOT EXISTS outbox (
                attempt_id TEXT PRIMARY KEY,
                instance_id TEXT NOT NULL,
                op_key TEXT NOT NULL,
                effect_id TEXT NOT NULL,
                fencing_epoch INTEGER NOT NULL,
                dedup_key TEXT,
                dedup_expires_ms INTEGER,
                payload_json TEXT NOT NULL,
                status TEXT NOT NULL,
                receipt_kind TEXT
            );

            CREATE INDEX IF NOT EXISTS idx_outbox_instance_attempt
                ON outbox(instance_id, attempt_id);

            CREATE INDEX IF NOT EXISTS idx_outbox_pending_op
                ON outbox(instance_id, op_key)
                WHERE status = 'DISPATCHED' AND receipt_kind IS NULL;

            CREATE TABLE IF NOT EXISTS approvals (
                instance_id TEXT NOT NULL,
                correlation_id TEXT NOT NULL,
                op_key TEXT NOT NULL,
                status TEXT NOT NULL,
                expires_ms INTEGER NOT NULL,
                decision_payload_json TEXT,
                resolved_at_ms INTEGER,
                PRIMARY KEY (instance_id, correlation_id),
                FOREIGN KEY (instance_id, op_key) REFERENCES obligations(instance_id, op_key)
            );

            CREATE INDEX IF NOT EXISTS idx_approvals_pending_expiry
                ON approvals(instance_id, expires_ms)
                WHERE status = 'PENDING';

            CREATE TABLE IF NOT EXISTS streams (
                instance_id TEXT NOT NULL,
                correlation_id TEXT NOT NULL,
                stream_id TEXT NOT NULL,
                last_chunk_seq INTEGER,
                finalized INTEGER NOT NULL,
                PRIMARY KEY (instance_id, correlation_id, stream_id)
            );
            ",
        )?;

        // Persisted unique Ledger identity so tickets minted on cloned/other DBs can NEVER apply here (P0-1!)
        let existing_id: Option<String> = conn
            .query_row(
                "SELECT value FROM ledger_meta WHERE key = 'ledger_id'",
                [],
                |r| r.get(0),
            )
            .optional()?;
        let ledger_id = match existing_id {
            Some(id) => id,
            None => {
                let nanos = SystemTime::now()
                    .duration_since(UNIX_EPOCH)
                    .map(|d| d.as_nanos())
                    .unwrap_or(0);
                let seq = LEDGER_ID_SEQ.fetch_add(1, Ordering::Relaxed);
                let raw = format!("mneme-ledger:{}:{nanos}:{seq}", std::process::id());
                let id = blake3::hash(raw.as_bytes()).to_hex().to_string();
                conn.execute(
                    "INSERT OR IGNORE INTO ledger_meta (key, value) VALUES ('ledger_id', ?1)",
                    params![id],
                )?;
                conn.query_row(
                    "SELECT value FROM ledger_meta WHERE key = 'ledger_id'",
                    [],
                    |r| r.get(0),
                )?
            }
        };
        Ok(Self { conn, ledger_id })
    }

    pub fn create_instance(
        &mut self,
        instance_id: &str,
        artifact_id: &ArtifactId,
        timestamp_ms: u64,
    ) -> Result<InstanceRow, LedgerError> {
        self.create_instance_full(instance_id, artifact_id, "", &FrozenVow::empty(), timestamp_ms)
    }

    pub fn create_instance_with_vow(
        &mut self,
        instance_id: &str,
        artifact_id: &ArtifactId,
        initial_vow: &FrozenVow,
        timestamp_ms: u64,
    ) -> Result<InstanceRow, LedgerError> {
        self.create_instance_full(instance_id, artifact_id, "", initial_vow, timestamp_ms)
    }

    pub fn create_instance_for_program(
        &mut self,
        instance_id: &str,
        program: &Program,
        timestamp_ms: u64,
    ) -> Result<InstanceRow, LedgerError> {
        self.create_instance_full(
            instance_id,
            &program.artifact_id,
            &program.content_hash(),
            &program.frozen_vow,
            timestamp_ms,
        )
    }

    fn create_instance_full(
        &mut self,
        instance_id: &str,
        artifact_id: &ArtifactId,
        artifact_content_hash: &str,
        initial_vow: &FrozenVow,
        timestamp_ms: u64,
    ) -> Result<InstanceRow, LedgerError> {
        let empty_hash = compute_obligations_hash(&[]);
        let vow_json = serde_json::to_string(initial_vow)?;
        let vow_hash = initial_vow.content_hash();
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        tx.execute(
            "INSERT INTO instances (
                instance_id, artifact_id, artifact_content_hash, fencing_epoch, journal_seq,
                next_attempt_seq, obligation_state_hash, cumulative_vow_json, cumulative_vow_hash, status
             ) VALUES (?1, ?2, ?3, 1, 0, 0, ?4, ?5, ?6, 'RUNNING')",
            params![
                instance_id,
                artifact_id.0,
                artifact_content_hash,
                empty_hash,
                vow_json,
                vow_hash
            ],
        )?;
        let seq = append_event_tx(
            &tx,
            instance_id,
            None,
            None,
            None,
            &JournalEventType::WorkflowStarted,
            None,
            &Val::Unit,
            1,
            timestamp_ms,
        )?;
        tx.commit()?;
        // Return the exact committed InstanceRow directly (eliminates post-commit re-read TOCTOU! Closes P0-J!)
        Ok(InstanceRow {
            instance_id: instance_id.to_string(),
            artifact_id: artifact_id.clone(),
            artifact_content_hash: artifact_content_hash.to_string(),
            fencing_epoch: 1,
            journal_seq: seq,
            next_attempt_seq: 0,
            obligation_state_hash: empty_hash,
            cumulative_vow_json: vow_json,
            cumulative_vow_hash: vow_hash,
            status: "RUNNING".to_string(),
        })
    }

    pub fn get_instance(&self, instance_id: &str) -> Result<InstanceRow, LedgerError> {
        get_instance_conn(&self.conn, instance_id)
    }

    /// Crate-internal full-fidelity clone from an immutable `SnapshotBundle` (gets a fresh `ledger_id`
    /// so no ticket minted on a clone can EVER be accepted by the original DB; closes P0-1 & P0-5!).
    pub(crate) fn clone_from_snapshot_bundle(
        bundle: &SnapshotBundle,
    ) -> Result<Ledger, LedgerError> {
        let mut cloned = Ledger::open_in_memory()?;
        let ctx = cloned
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let inst = &bundle.instance;
        ctx.execute(
            "INSERT INTO instances (
                instance_id, artifact_id, artifact_content_hash, fencing_epoch, journal_seq,
                next_attempt_seq, obligation_state_hash, cumulative_vow_json, cumulative_vow_hash, status
             ) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10)",
            params![
                inst.instance_id,
                inst.artifact_id.0,
                inst.artifact_content_hash,
                inst.fencing_epoch as i64,
                inst.journal_seq as i64,
                inst.next_attempt_seq as i64,
                inst.obligation_state_hash,
                inst.cumulative_vow_json,
                inst.cumulative_vow_hash,
                inst.status,
            ],
        )?;
        if !bundle.events.is_empty() {
            let mut stmt = ctx.prepare(
                "INSERT INTO journal_events (
                    instance_id, seq, attempt_id, operation_id_json, effect_id,
                    event_type_json, input_digest, payload_json, emitter_epoch, timestamp_ms
                 ) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10)",
            )?;
            for ev in &bundle.events {
                let op_json = match &ev.operation_id {
                    Some(op) => Some(serde_json::to_string(op)?),
                    None => None,
                };
                stmt.execute(params![
                    ev.instance_id,
                    ev.seq as i64,
                    ev.attempt_id.as_ref().map(|a| a.0.as_str()),
                    op_json,
                    ev.effect_id.as_ref().map(|e| e.0.as_str()),
                    serde_json::to_string(&ev.event_type)?,
                    ev.input_digest,
                    serde_json::to_string(&ev.payload)?,
                    ev.emitter_epoch as i64,
                    ev.timestamp_ms as i64,
                ])?;
            }
        }
        if !bundle.obligations.is_empty() {
            let mut stmt = ctx.prepare(
                "INSERT INTO obligations (
                    instance_id, op_key, operation_id_json, effect_id, contract_ver, parent_op_key,
                    state_json, external_status_json, input_digest, dedup_key, dedup_expires_ms,
                    last_attempt_id, created_ms, updated_seq
                 ) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12, ?13, ?14)",
            )?;
            for ob in &bundle.obligations {
                stmt.execute(params![
                    ob.instance_id,
                    ob.operation_id.canonical_key(),
                    serde_json::to_string(&ob.operation_id)?,
                    ob.effect_id.0,
                    ob.contract_ver as i64,
                    ob.parent_op_key,
                    serde_json::to_string(&ob.state)?,
                    serde_json::to_string(&ob.external_status)?,
                    ob.input_digest,
                    ob.dedup_key,
                    ob.dedup_expires_ms.map(|v| v as i64),
                    ob.last_attempt_id.as_ref().map(|a| a.0.as_str()),
                    ob.created_ms as i64,
                    ob.updated_seq as i64,
                ])?;
            }
        }
        if !bundle.outbox.is_empty() {
            let mut stmt = ctx.prepare(
                "INSERT INTO outbox (
                    attempt_id, instance_id, op_key, effect_id, fencing_epoch,
                    dedup_key, dedup_expires_ms, payload_json, status, receipt_kind
                 ) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10)",
            )?;
            for row in &bundle.outbox {
                stmt.execute(params![
                    row.attempt_id.0,
                    row.instance_id,
                    row.op_key,
                    row.effect_id.0,
                    row.fencing_epoch as i64,
                    row.dedup_key,
                    row.dedup_expires_ms.map(|v| v as i64),
                    serde_json::to_string(&row.payload)?,
                    row.status,
                    row.receipt_kind,
                ])?;
            }
        }
        if !bundle.approvals.is_empty() {
            let mut stmt = ctx.prepare(
                "INSERT INTO approvals (
                    instance_id, correlation_id, op_key, status, expires_ms,
                    decision_payload_json, resolved_at_ms
                 ) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7)",
            )?;
            for ap in &bundle.approvals {
                let dec_json = match &ap.decision_payload {
                    Some(v) => Some(serde_json::to_string(v)?),
                    None => None,
                };
                stmt.execute(params![
                    ap.instance_id,
                    ap.correlation_id,
                    ap.op_key,
                    ap.status,
                    ap.expires_ms as i64,
                    dec_json,
                    ap.resolved_at_ms.map(|v| v as i64),
                ])?;
            }
        }
        if !bundle.streams.is_empty() {
            let mut stmt = ctx.prepare(
                "INSERT INTO streams (
                    instance_id, correlation_id, stream_id, last_chunk_seq, finalized
                 ) VALUES (?1, ?2, ?3, ?4, ?5)",
            )?;
            for st in &bundle.streams {
                stmt.execute(params![
                    st.instance_id,
                    st.correlation_id,
                    st.stream_id,
                    st.last_chunk_seq.map(|v| v as i64),
                    i64::from(st.finalized),
                ])?;
            }
        }
        ctx.commit()?;

        let post = cloned.get_instance(&inst.instance_id)?;
        let parsed_vow: FrozenVow = serde_json::from_str(&post.cumulative_vow_json)?;
        if post.obligation_state_hash != inst.obligation_state_hash
            || post.journal_seq != inst.journal_seq
            || post.fencing_epoch != inst.fencing_epoch
            || post.cumulative_vow_hash != inst.cumulative_vow_hash
            || parsed_vow.content_hash() != post.cumulative_vow_hash
        {
            return Err(LedgerError::InvalidTransition(
                "post-clone consistency check failed".to_string(),
            ));
        }
        Ok(cloned)
    }

    /// Fast raw-page clone of an already-built in-memory template `Ledger` via SQLite `Backup`
    /// (skips DDL, SQL INSERTs, and JSON serialization per L3 DST scenario; assigns fresh `ledger_id`!).
    pub(crate) fn clone_in_memory_via_backup(&self) -> Result<Ledger, LedgerError> {
        let mut mem = Connection::open_in_memory()?;
        {
            let backup = rusqlite::backup::Backup::new(&self.conn, &mut mem)?;
            backup.run_to_completion(256, Duration::from_millis(0), None)?;
        }
        mem.pragma_update(None, "foreign_keys", "ON")?;
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let seq = LEDGER_ID_SEQ.fetch_add(1, Ordering::Relaxed);
        let fresh_id = blake3::hash(format!("clone:{}:{nanos}:{seq}", std::process::id()).as_bytes())
            .to_hex()
            .to_string();
        mem.execute(
            "UPDATE ledger_meta SET value = ?1 WHERE key = 'ledger_id'",
            params![fresh_id],
        )?;
        Ok(Ledger {
            conn: mem,
            ledger_id: fresh_id,
        })
    }

    pub fn clone_instance_to_memory(&mut self, instance_id: &str) -> Result<Ledger, LedgerError> {
        let bundle = self.capture_verification_snapshot(instance_id)?;
        Self::clone_from_snapshot_bundle(&bundle)
    }

    pub fn list_obligations(&self, instance_id: &str) -> Result<Vec<ObligationRecord>, LedgerError> {
        list_obligations_conn(&self.conn, instance_id)
    }

    pub fn list_events(&self, instance_id: &str) -> Result<Vec<JournalEvent>, LedgerError> {
        list_events_conn(&self.conn, instance_id)
    }

    pub fn list_outbox(&self, instance_id: &str) -> Result<Vec<OutboxRow>, LedgerError> {
        list_outbox_conn(&self.conn, instance_id)
    }

    pub fn list_approvals(&self, instance_id: &str) -> Result<Vec<ApprovalRow>, LedgerError> {
        list_approvals_conn(&self.conn, instance_id)
    }

    pub fn list_streams(&self, instance_id: &str) -> Result<Vec<StreamRow>, LedgerError> {
        list_streams_conn(&self.conn, instance_id)
    }
}

#[cfg(test)]
mod tests {
    use super::append_wal_suffix;
    use std::ffi::OsString;
    use std::path::PathBuf;

    #[test]
    fn append_wal_suffix_preserves_raw_non_utf8_os_string() {
        #[cfg(windows)]
        {
            use std::os::windows::ffi::{OsStrExt, OsStringExt};
            // Unpaired UTF-16 surrogate (0xD800) cannot survive `.display()` round-tripping.
            let raw: Vec<u16> = vec![b'd' as u16, b'b' as u16, 0xD800, b'.' as u16, b'd' as u16, b'b' as u16];
            let p = PathBuf::from(OsString::from_wide(&raw));
            let wal = append_wal_suffix(&p);
            let mut expected = raw;
            expected.extend("-wal".encode_utf16());
            let actual: Vec<u16> = wal.as_os_str().encode_wide().collect();
            assert_eq!(actual, expected);
        }
        #[cfg(unix)]
        {
            use std::os::unix::ffi::{OsStrExt, OsStringExt};
            let raw: Vec<u8> = vec![b'd', b'b', 0xFF, b'.', b'd', b'b'];
            let p = PathBuf::from(OsString::from_vec(raw.clone()));
            let wal = append_wal_suffix(&p);
            let mut expected = raw;
            expected.extend_from_slice(b"-wal");
            assert_eq!(wal.as_os_str().as_bytes(), expected.as_slice());
        }
    }
}
