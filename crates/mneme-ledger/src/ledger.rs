//! Core SQLite WAL Ledger implementation:
//! - Hardened zero-mutation cryptographic read-only snapshots (symlink refusal, raw OsString `-wal`,
//!   pre/post streaming BLAKE3 stability, `PRAGMA quick_check(1)`)
//! - Atomic durable outbox, monotonic receipt reducer, and obligation transitions
//! - Unified Dual-Layer Evidence store + canonical projection
//! - Domain-agnostic Fencing Handoff CAS
//! - Tier-1 canonically-ordered deadlock-free Exclusive Borrowing admission control

use crate::types::{
    AttemptId, BorrowOutcome, CasOutcome, EvidenceFinality, EvidenceRecord, ExternalFactStatus,
    HandoffSnapshot, HandoffTicket, InstanceRow, JournalEvent, JournalEventType, LedgerError,
    ObligationRecord, ObligationState, OperationId, PrincipalId, ProjectedEvidence, ReceiptOutcome,
    ResourceLease, canonical_json_digest, checked_i64, checked_u64,
};
use rusqlite::{Connection, OptionalExtension, TransactionBehavior, params};
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

static LEDGER_ID_SEQ: AtomicU64 = AtomicU64::new(1);
static TEMP_DIR_SEQ: AtomicU64 = AtomicU64::new(1);

fn append_wal_suffix(p: &Path) -> PathBuf {
    let mut os = p.as_os_str().to_os_string();
    os.push("-wal");
    PathBuf::from(os)
}

fn read_optional_bytes(p: &Path) -> Result<Option<Vec<u8>>, LedgerError> {
    match std::fs::read(p) {
        Ok(b) => Ok(Some(b)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(LedgerError::Sql(format!("read `{}`: {e}", p.display()))),
    }
}

fn hash_file_streaming(p: &Path) -> Result<Option<[u8; 32]>, LedgerError> {
    match std::fs::File::open(p) {
        Ok(mut f) => {
            let mut h = blake3::Hasher::new();
            h.update_reader(&mut f)
                .map_err(|e| LedgerError::Sql(format!("hash `{}`: {e}", p.display())))?;
            Ok(Some(*h.finalize().as_bytes()))
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(LedgerError::Sql(format!("open `{}`: {e}", p.display()))),
    }
}

pub struct Ledger {
    conn: Connection,
    ledger_id: String,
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

    /// Open an EXISTING initialized ledger with ZERO filesystem mutation in its directory
    /// and cryptographic BLAKE3 snapshot stability verification.
    pub fn open_existing_read_only(path: &Path) -> Result<Self, LedgerError> {
        let sym_meta = std::fs::symlink_metadata(path).map_err(|e| {
            LedgerError::Sql(format!("stat ledger `{}`: {e}", path.display()))
        })?;
        if sym_meta.file_type().is_symlink() {
            return Err(LedgerError::Sql(format!(
                "refusing to open symlinked ledger `{}`; pass canonical path",
                path.display()
            )));
        }
        if !sym_meta.is_file() {
            return Err(LedgerError::Sql(format!(
                "ledger path is not a regular file: {}",
                path.display()
            )));
        }
        let abs_db = std::path::absolute(path)
            .map_err(|e| LedgerError::Sql(format!("abs `{}`: {e}", path.display())))?;
        let canonical_db = std::fs::canonicalize(path)
            .map_err(|e| LedgerError::Sql(format!("canonicalize `{}`: {e}", path.display())))?;
        #[cfg(windows)]
        let primary_db = abs_db.clone();
        #[cfg(not(windows))]
        let primary_db = canonical_db.clone();
        let alt_db = if cfg!(windows) { &canonical_db } else { &abs_db };

        let wal_path = append_wal_suffix(&primary_db);
        let alt_wal_path = append_wal_suffix(alt_db);
        // Reject symlinked WAL sidecar (P1 #11):
        match std::fs::symlink_metadata(&wal_path) {
            Ok(m) if m.file_type().is_symlink() => {
                return Err(LedgerError::Sql(format!(
                    "refusing symlinked WAL sidecar `{}`",
                    wal_path.display()
                )));
            }
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(LedgerError::Sql(format!(
                    "stat WAL `{}`: {e}",
                    wal_path.display()
                )));
            }
        }
        let mut last_err = String::new();
        let mut saw_conflict = false;

        for attempt in 0..5u32 {
            let db_bytes = std::fs::read(&primary_db)
                .map_err(|e| LedgerError::Sql(format!("read `{}`: {e}", primary_db.display())))?;
            let wal_bytes = read_optional_bytes(&wal_path)?;
            if alt_wal_path != wal_path {
                let alt_wal = read_optional_bytes(&alt_wal_path)?;
                if wal_bytes != alt_wal {
                    return Err(LedgerError::Sql(format!(
                        "ambiguous WAL sidecar across symlinked path (`{}` vs `{}`)",
                        wal_path.display(),
                        alt_wal_path.display()
                    )));
                }
            }
            let pre_db = *blake3::hash(&db_bytes).as_bytes();
            let pre_wal = wal_bytes.as_deref().map(|b| *blake3::hash(b).as_bytes());
            let post_db = hash_file_streaming(&primary_db)?.ok_or_else(|| {
                LedgerError::Sql(format!("ledger vanished during read `{}`", primary_db.display()))
            })?;
            let post_wal = hash_file_streaming(&wal_path)?;
            if pre_db != post_db || pre_wal != post_wal {
                saw_conflict = true;
                last_err = "concurrent WAL write detected (BLAKE3 changed during read)".into();
                std::thread::sleep(Duration::from_millis(10 * u64::from(attempt + 1)));
                continue;
            }

            let stage_dir = create_exclusive_temp_dir()?;
            let staged_db = stage_dir.join("snapshot.sqlite");
            let staged_wal = append_wal_suffix(&staged_db);
            let restore_res = (|| -> Result<Connection, LedgerError> {
                std::fs::write(&staged_db, &db_bytes)
                    .map_err(|e| LedgerError::Sql(format!("stage db: {e}")))?;
                if let Some(wb) = &wal_bytes {
                    std::fs::write(&staged_wal, wb)
                        .map_err(|e| LedgerError::Sql(format!("stage wal: {e}")))?;
                }
                let src = Connection::open(&staged_db)?;
                let mut mem = Connection::open_in_memory()?;
                {
                    let backup = rusqlite::backup::Backup::new(&src, &mut mem)?;
                    backup.run_to_completion(100, Duration::from_millis(5), None)?;
                }
                let check: String =
                    mem.query_row("PRAGMA quick_check(1)", [], |r| r.get(0))?;
                if check != "ok" {
                    return Err(LedgerError::SnapshotConflict(format!(
                        "PRAGMA quick_check failed: {check}"
                    )));
                }
                Ok(mem)
            })();
            let _ = std::fs::remove_dir_all(&stage_dir);

            match restore_res {
                Ok(mem) => {
                    let lid: String = mem
                        .query_row("SELECT val FROM ledger_meta WHERE key = 'ledger_id'", [], |r| {
                            r.get(0)
                        })
                        .map_err(|e| LedgerError::Sql(format!("uninitialized ledger: {e}")))?;
                    // Enforce true read-only connection so accidental writes fail loudly (fixes P1 #11)!
                    mem.pragma_update(None, "query_only", true)?;
                    return Ok(Self {
                        conn: mem,
                        ledger_id: lid,
                    });
                }
                Err(LedgerError::SnapshotConflict(m)) => {
                    saw_conflict = true;
                    last_err = m;
                    std::thread::sleep(Duration::from_millis(10 * u64::from(attempt + 1)));
                }
                Err(e) => return Err(e),
            }
        }
        if saw_conflict {
            Err(LedgerError::SnapshotConflict(last_err))
        } else {
            Err(LedgerError::Sql(last_err))
        }
    }

    fn init(conn: Connection) -> Result<Self, LedgerError> {
        conn.execute_batch(
            "CREATE TABLE IF NOT EXISTS ledger_meta (
                key TEXT PRIMARY KEY,
                val TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS instances (
                instance_id TEXT PRIMARY KEY,
                principal_id TEXT NOT NULL,
                fencing_epoch INTEGER NOT NULL CHECK (fencing_epoch >= 0),
                journal_seq INTEGER NOT NULL CHECK (journal_seq >= 0),
                next_attempt_seq INTEGER NOT NULL CHECK (next_attempt_seq >= 0),
                obligation_state_hash TEXT NOT NULL,
                evidence_state_hash TEXT NOT NULL,
                status TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS journal_events (
                instance_id TEXT NOT NULL,
                seq INTEGER NOT NULL CHECK (seq >= 0),
                attempt_id TEXT,
                op_key TEXT,
                event_type_json TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                emitter_epoch INTEGER NOT NULL CHECK (emitter_epoch >= 0),
                timestamp_ms INTEGER NOT NULL CHECK (timestamp_ms >= 0),
                PRIMARY KEY (instance_id, seq)
            );
            CREATE TABLE IF NOT EXISTS obligations (
                instance_id TEXT NOT NULL,
                op_key TEXT NOT NULL,
                operation_id_json TEXT NOT NULL,
                state_json TEXT NOT NULL,
                external_status_json TEXT NOT NULL,
                input_digest TEXT NOT NULL,
                dedup_key TEXT,
                dedup_expires_ms INTEGER CHECK (dedup_expires_ms IS NULL OR dedup_expires_ms >= 0),
                last_attempt_id TEXT,
                created_ms INTEGER NOT NULL CHECK (created_ms >= 0),
                updated_seq INTEGER NOT NULL CHECK (updated_seq >= 0),
                PRIMARY KEY (instance_id, op_key)
            );
            CREATE TABLE IF NOT EXISTS outbox (
                attempt_id TEXT PRIMARY KEY,
                instance_id TEXT NOT NULL,
                op_key TEXT NOT NULL,
                fencing_epoch INTEGER NOT NULL CHECK (fencing_epoch >= 0),
                dedup_key TEXT,
                dedup_expires_ms INTEGER CHECK (dedup_expires_ms IS NULL OR dedup_expires_ms >= 0),
                input_digest TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                status TEXT NOT NULL,
                receipt_kind TEXT
            );
            CREATE TABLE IF NOT EXISTS evidence (
                instance_id TEXT NOT NULL,
                subject TEXT NOT NULL,
                attribute TEXT NOT NULL,
                record_json TEXT NOT NULL,
                updated_seq INTEGER NOT NULL CHECK (updated_seq >= 0),
                PRIMARY KEY (instance_id, subject, attribute)
            );
            CREATE TABLE IF NOT EXISTS resource_leases (
                resource_key TEXT PRIMARY KEY,
                instance_id TEXT NOT NULL,
                owner_epoch INTEGER NOT NULL CHECK (owner_epoch >= 0),
                held_for_op_key TEXT,
                acquired_ms INTEGER NOT NULL CHECK (acquired_ms >= 0)
            );",
        )?;

        // Race-free `ledger_id` initialization (fixes P1 #10 TOCTOU)!
        let seq = LEDGER_ID_SEQ.fetch_add(1, Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let candidate_id = format!("mneme-ledger-{}-{}-{seq}", std::process::id(), nanos);
        conn.execute(
            "INSERT OR IGNORE INTO ledger_meta(key, val) VALUES ('ledger_id', ?1)",
            params![candidate_id],
        )?;
        let ledger_id: String = conn.query_row(
            "SELECT val FROM ledger_meta WHERE key = 'ledger_id'",
            [],
            |r| r.get(0),
        )?;

        Ok(Self { conn, ledger_id })
    }

    pub fn create_instance(
        &mut self,
        instance_id: &str,
        initial_principal: &PrincipalId,
        timestamp_ms: u64,
    ) -> Result<(), LedgerError> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let exists: Option<i64> = tx
            .query_row(
                "SELECT 1 FROM instances WHERE instance_id = ?1",
                params![instance_id],
                |r| r.get(0),
            )
            .optional()?;
        if exists.is_some() {
            return Err(LedgerError::AlreadyExists(format!(
                "instance `{instance_id}` already exists"
            )));
        }
        let empty_hash = blake3::hash(b"").to_hex().to_string();
        tx.execute(
            "INSERT INTO instances(
                instance_id, principal_id, fencing_epoch, journal_seq, next_attempt_seq,
                obligation_state_hash, evidence_state_hash, status
             ) VALUES (?1, ?2, 1, 0, 0, ?3, ?3, 'RUNNING')",
            params![instance_id, initial_principal.0, empty_hash],
        )?;
        append_event_tx(
            &tx,
            instance_id,
            None,
            None,
            &JournalEventType::InstanceCreated,
            &json!({ "principal_id": initial_principal.0 }),
            1,
            timestamp_ms,
        )?;
        tx.commit()?;
        Ok(())
    }

    pub fn get_instance(&self, instance_id: &str) -> Result<InstanceRow, LedgerError> {
        get_instance_conn(&self.conn, instance_id)
    }

    // ------------------------------------------------------------------------
    // Durable Outbox & Monotonic Receipt Reducer
    // ------------------------------------------------------------------------

    #[allow(clippy::too_many_arguments)]
    pub fn record_initial_intent(
        &mut self,
        instance_id: &str,
        emitter_epoch: u64,
        op_id: &OperationId,
        input: &Value,
        dedup_key: Option<&str>,
        dedup_expires_ms: Option<u64>,
        timestamp_ms: u64,
    ) -> Result<(u64, AttemptId), LedgerError> {
        check_op_instance_match(instance_id, op_id)?;
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let cur_epoch = check_epoch_exact_tx(&tx, instance_id, emitter_epoch)?;
        let op_key = op_id.canonical_key();
        let input_digest = canonical_json_digest(input);

        let existing: Option<String> = tx
            .query_row(
                "SELECT input_digest FROM obligations WHERE instance_id = ?1 AND op_key = ?2",
                params![instance_id, op_key],
                |r| r.get(0),
            )
            .optional()?;
        if let Some(prev_digest) = existing {
            if prev_digest != input_digest {
                return Err(LedgerError::InputDigestMismatch {
                    op_key,
                    recorded_digest: prev_digest,
                    attempted_digest: input_digest,
                });
            }
            return Err(LedgerError::AlreadyExists(format!(
                "obligation `{op_key}` already exists"
            )));
        }

        let attempt_id = alloc_attempt_id_tx(&tx, instance_id)?;
        let seq = append_event_tx(
            &tx,
            instance_id,
            Some(&attempt_id),
            Some(&op_key),
            &JournalEventType::OperationRequested,
            input,
            cur_epoch,
            timestamp_ms,
        )?;

        let op_json = serde_json::to_string(op_id)?;
        let st_json = serde_json::to_string(&ObligationState::InFlight)?;
        let ext_json = serde_json::to_string(&ExternalFactStatus::None)?;
        let payload_json = serde_json::to_string(input)?;
        let exp_i64 = dedup_expires_ms
            .map(|v| checked_i64("dedup_expires_ms", v))
            .transpose()?;

        tx.execute(
            "INSERT INTO obligations(
                instance_id, op_key, operation_id_json, state_json, external_status_json,
                input_digest, dedup_key, dedup_expires_ms, last_attempt_id, created_ms, updated_seq
             ) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11)",
            params![
                instance_id,
                op_key,
                op_json,
                st_json,
                ext_json,
                input_digest,
                dedup_key,
                exp_i64,
                attempt_id.0,
                checked_i64("created_ms", timestamp_ms)?,
                checked_i64("updated_seq", seq)?,
            ],
        )?;
        tx.execute(
            "INSERT INTO outbox(
                attempt_id, instance_id, op_key, fencing_epoch, dedup_key, dedup_expires_ms,
                input_digest, payload_json, status, receipt_kind
             ) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, 'DISPATCHED', NULL)",
            params![
                attempt_id.0,
                instance_id,
                op_key,
                checked_i64("fencing_epoch", cur_epoch)?,
                dedup_key,
                exp_i64,
                input_digest,
                payload_json,
            ],
        )?;

        refresh_obligation_hash_tx(&tx, instance_id)?;
        tx.commit()?;
        Ok((seq, attempt_id))
    }

    #[allow(clippy::too_many_arguments)]
    pub fn claim_outbox_attempt_for_dispatch(
        &mut self,
        instance_id: &str,
        attempt_id: &AttemptId,
        op_id: &OperationId,
        expected_epoch: u64,
        dedup_key: Option<&str>,
        input_digest: &str,
        timestamp_ms: u64,
    ) -> Result<(), LedgerError> {
        check_op_instance_match(instance_id, op_id)?;
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let cur_epoch = check_epoch_exact_tx(&tx, instance_id, expected_epoch)?;
        let op_key = op_id.canonical_key();

        type OutboxVerifyRow = (String, i64, Option<String>, String, String);
        let row: Option<OutboxVerifyRow> = tx
            .query_row(
                "SELECT op_key, fencing_epoch, dedup_key, input_digest, status
                 FROM outbox WHERE attempt_id = ?1 AND instance_id = ?2",
                params![attempt_id.0, instance_id],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, r.get(4)?)),
            )
            .optional()?;
        let (rec_op, rec_epoch, rec_dedup, rec_digest, status) =
            row.ok_or_else(|| LedgerError::UnknownAttempt(attempt_id.0.clone()))?;
        let rec_epoch_u64 = checked_u64("outbox.fencing_epoch", rec_epoch)?;
        if rec_op != op_key
            || rec_epoch_u64 != expected_epoch
            || rec_dedup.as_deref() != dedup_key
            || rec_digest != input_digest
            || status != "DISPATCHED"
        {
            return Err(LedgerError::InvalidTransition(format!(
                "outbox claim mismatch on `{}` (status={status})",
                attempt_id.0
            )));
        }

        tx.execute(
            "UPDATE outbox SET status = 'CLAIMED' WHERE attempt_id = ?1 AND instance_id = ?2",
            params![attempt_id.0, instance_id],
        )?;
        // Bump journal_seq & refresh obligation/outbox hash so stale HandoffSnapshots conflict (fixes P1 #8)!
        append_event_tx(
            &tx,
            instance_id,
            Some(attempt_id),
            Some(&op_key),
            &JournalEventType::OutboxClaimed,
            &json!({ "attempt_id": attempt_id.0 }),
            cur_epoch,
            timestamp_ms,
        )?;
        refresh_obligation_hash_tx(&tx, instance_id)?;
        tx.commit()?;
        Ok(())
    }

    pub fn ingest_attempt_receipt(
        &mut self,
        instance_id: &str,
        attempt_id: &AttemptId,
        emitter_epoch: u64,
        committed: bool,
        payload: &Value,
        timestamp_ms: u64,
    ) -> Result<ReceiptOutcome, LedgerError> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        // Enforce active instance fencing epoch (fixes P0 #1: fenced-out principals CANNOT inject receipts,
        // while the active post-handoff principal CAN ingest late receipts from earlier epochs <= cur_epoch!).
        let cur_epoch = check_epoch_exact_tx(&tx, instance_id, emitter_epoch)?;

        let row: Option<(String, i64, Option<String>)> = tx
            .query_row(
                "SELECT op_key, fencing_epoch, receipt_kind
                 FROM outbox WHERE attempt_id = ?1 AND instance_id = ?2",
                params![attempt_id.0, instance_id],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
            )
            .optional()?;
        let (op_key, outbox_epoch_raw, prev_receipt) =
            row.ok_or_else(|| LedgerError::UnknownAttempt(attempt_id.0.clone()))?;
        let outbox_epoch = checked_u64("outbox.fencing_epoch", outbox_epoch_raw)?;
        if outbox_epoch > cur_epoch {
            return Err(LedgerError::FencingRejected {
                emitter_epoch: cur_epoch,
                current_epoch: outbox_epoch,
            });
        }

        let new_kind = if committed { "COMMITTED" } else { "FAILED" };
        if let Some(prev) = prev_receipt {
            if prev == new_kind {
                tx.commit()?;
                return Ok(ReceiptOutcome::DuplicateIgnored);
            }
            // Conflicting receipt on same attempt -> monotonic escalation to Conflict!
            let seq = append_event_tx(
                &tx,
                instance_id,
                Some(attempt_id),
                Some(&op_key),
                &JournalEventType::ReceiptConflict,
                payload,
                cur_epoch,
                timestamp_ms,
            )?;
            let st_json = serde_json::to_string(&ObligationState::Reconciling)?;
            let ext_json = serde_json::to_string(&ExternalFactStatus::Conflict)?;
            tx.execute(
                "UPDATE obligations SET state_json = ?1, external_status_json = ?2, updated_seq = ?3
                 WHERE instance_id = ?4 AND op_key = ?5",
                params![st_json, ext_json, checked_i64("updated_seq", seq)?, instance_id, op_key],
            )?;
            tx.execute(
                "UPDATE outbox SET status = 'CONFLICT', receipt_kind = 'CONFLICT'
                 WHERE attempt_id = ?1 AND instance_id = ?2",
                params![attempt_id.0, instance_id],
            )?;
            refresh_obligation_hash_tx(&tx, instance_id)?;
            tx.commit()?;
            return Ok(ReceiptOutcome::ConflictEscalated);
        }

        let (cur_st_json, cur_ext_json): (String, String) = tx.query_row(
            "SELECT state_json, external_status_json FROM obligations WHERE instance_id = ?1 AND op_key = ?2",
            params![instance_id, op_key],
            |r| Ok((r.get(0)?, r.get(1)?)),
        )?;
        let cur_st: ObligationState = serde_json::from_str(&cur_st_json)?;
        let cur_ext: ExternalFactStatus = serde_json::from_str(&cur_ext_json)?;
        let (next_state, next_ext, ev_type, outcome) = match (cur_st, cur_ext, committed) {
            (_, ExternalFactStatus::ConfirmedCommitted, false)
            | (_, ExternalFactStatus::ConfirmedFailed, true)
            | (_, ExternalFactStatus::Conflict, _)
            | (ObligationState::Settled, _, false) => (
                ObligationState::Reconciling,
                ExternalFactStatus::Conflict,
                JournalEventType::ReceiptConflict,
                ReceiptOutcome::ConflictEscalated,
            ),
            // Preserve `Settled` when a late matching commit receipt arrives (fixes P0 #1)!
            (ObligationState::Settled, _, true) => (
                ObligationState::Settled,
                ExternalFactStatus::ConfirmedCommitted,
                JournalEventType::ReceiptCommitted,
                ReceiptOutcome::Applied,
            ),
            (_, _, true) => (
                ObligationState::CommittedUnconsumed,
                ExternalFactStatus::ConfirmedCommitted,
                JournalEventType::ReceiptCommitted,
                ReceiptOutcome::Applied,
            ),
            (_, _, false) => (
                ObligationState::Failed,
                ExternalFactStatus::ConfirmedFailed,
                JournalEventType::ReceiptFailed,
                ReceiptOutcome::Applied,
            ),
        };

        let seq = append_event_tx(
            &tx,
            instance_id,
            Some(attempt_id),
            Some(&op_key),
            &ev_type,
            payload,
            cur_epoch,
            timestamp_ms,
        )?;
        tx.execute(
            "UPDATE obligations SET state_json = ?1, external_status_json = ?2, updated_seq = ?3
             WHERE instance_id = ?4 AND op_key = ?5",
            params![
                serde_json::to_string(&next_state)?,
                serde_json::to_string(&next_ext)?,
                checked_i64("updated_seq", seq)?,
                instance_id,
                op_key,
            ],
        )?;
        tx.execute(
            "UPDATE outbox SET status = 'RECEIPTED', receipt_kind = ?1
             WHERE attempt_id = ?2 AND instance_id = ?3",
            params![new_kind, attempt_id.0, instance_id],
        )?;
        refresh_obligation_hash_tx(&tx, instance_id)?;
        tx.commit()?;
        Ok(outcome)
    }

    pub fn mark_unknown_if_in_flight(
        &mut self,
        instance_id: &str,
        emitter_epoch: u64,
        op_id: &OperationId,
        note: &Value,
        timestamp_ms: u64,
    ) -> Result<bool, LedgerError> {
        check_op_instance_match(instance_id, op_id)?;
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let cur_epoch = check_epoch_exact_tx(&tx, instance_id, emitter_epoch)?;
        let op_key = op_id.canonical_key();
        let st_json: String = tx
            .query_row(
                "SELECT state_json FROM obligations WHERE instance_id = ?1 AND op_key = ?2",
                params![instance_id, op_key],
                |r| r.get(0),
            )
            .optional()?
            .ok_or_else(|| LedgerError::NotFound(op_key.clone()))?;
        let st: ObligationState = serde_json::from_str(&st_json)?;
        match st {
            ObligationState::Requested | ObligationState::InFlight => {
                let seq = append_event_tx(
                    &tx,
                    instance_id,
                    None,
                    Some(&op_key),
                    &JournalEventType::MarkedUnknown,
                    note,
                    cur_epoch,
                    timestamp_ms,
                )?;
                tx.execute(
                    "UPDATE obligations SET state_json = ?1, updated_seq = ?2
                     WHERE instance_id = ?3 AND op_key = ?4",
                    params![
                        serde_json::to_string(&ObligationState::Unknown)?,
                        checked_i64("updated_seq", seq)?,
                        instance_id,
                        op_key,
                    ],
                )?;
                refresh_obligation_hash_tx(&tx, instance_id)?;
                tx.commit()?;
                Ok(true)
            }
            _ => {
                tx.commit()?;
                Ok(false)
            }
        }
    }

    pub fn settle_obligation(
        &mut self,
        instance_id: &str,
        emitter_epoch: u64,
        op_id: &OperationId,
        note: &Value,
        timestamp_ms: u64,
    ) -> Result<(), LedgerError> {
        check_op_instance_match(instance_id, op_id)?;
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let cur_epoch = check_epoch_exact_tx(&tx, instance_id, emitter_epoch)?;
        let op_key = op_id.canonical_key();
        // Enforce legal settlement transition (fixes P1 #12: cannot settle Requested/InFlight/Unknown/Failed/Conflict!)
        let cur_row: Option<(String, String)> = tx
            .query_row(
                "SELECT state_json, external_status_json FROM obligations
                 WHERE instance_id = ?1 AND op_key = ?2",
                params![instance_id, op_key],
                |r| Ok((r.get(0)?, r.get(1)?)),
            )
            .optional()?;
        let (st_json, ext_json) = cur_row.ok_or_else(|| LedgerError::NotFound(op_key.clone()))?;
        let cur_st: ObligationState = serde_json::from_str(&st_json)?;
        let cur_ext: ExternalFactStatus = serde_json::from_str(&ext_json)?;
        if cur_ext == ExternalFactStatus::Conflict {
            return Err(LedgerError::InvalidTransition(format!(
                "cannot settle conflicted obligation `{op_key}` directly"
            )));
        }
        match cur_st {
            ObligationState::CommittedUnconsumed
            | ObligationState::Reconciling
            | ObligationState::Escalated { .. } => {}
            other => {
                return Err(LedgerError::InvalidTransition(format!(
                    "cannot settle obligation `{op_key}` from state {other:?}"
                )));
            }
        }
        let seq = append_event_tx(
            &tx,
            instance_id,
            None,
            Some(&op_key),
            &JournalEventType::ObligationTransition,
            note,
            cur_epoch,
            timestamp_ms,
        )?;
        tx.execute(
            "UPDATE obligations SET state_json = ?1, updated_seq = ?2
             WHERE instance_id = ?3 AND op_key = ?4",
            params![
                serde_json::to_string(&ObligationState::Settled)?,
                checked_i64("updated_seq", seq)?,
                instance_id,
                op_key,
            ],
        )?;
        refresh_obligation_hash_tx(&tx, instance_id)?;
        tx.commit()?;
        Ok(())
    }

    pub fn list_obligations(&self, instance_id: &str) -> Result<Vec<ObligationRecord>, LedgerError> {
        let mut stmt = self.conn.prepare_cached(
            "SELECT instance_id, operation_id_json, state_json, external_status_json,
                    input_digest, dedup_key, dedup_expires_ms, last_attempt_id, created_ms, updated_seq
             FROM obligations WHERE instance_id = ?1 ORDER BY op_key ASC",
        )?;
        let rows = stmt.query_map(params![instance_id], |r| {
            Ok((
                r.get::<_, String>(0)?,
                r.get::<_, String>(1)?,
                r.get::<_, String>(2)?,
                r.get::<_, String>(3)?,
                r.get::<_, String>(4)?,
                r.get::<_, Option<String>>(5)?,
                r.get::<_, Option<i64>>(6)?,
                r.get::<_, Option<String>>(7)?,
                r.get::<_, i64>(8)?,
                r.get::<_, i64>(9)?,
            ))
        })?;
        let mut out = Vec::new();
        for row in rows {
            let (inst, op_j, st_j, ext_j, dig, dk, dexp, latt, cms, useq) = row?;
            out.push(ObligationRecord {
                instance_id: inst,
                operation_id: serde_json::from_str(&op_j)?,
                state: serde_json::from_str(&st_j)?,
                external_status: serde_json::from_str(&ext_j)?,
                input_digest: dig,
                dedup_key: dk,
                dedup_expires_ms: dexp.map(|v| checked_u64("dedup_expires_ms", v)).transpose()?,
                last_attempt_id: latt.map(AttemptId),
                created_ms: checked_u64("created_ms", cms)?,
                updated_seq: checked_u64("updated_seq", useq)?,
            });
        }
        Ok(out)
    }

    // ------------------------------------------------------------------------
    // Unified Dual-Layer Evidence Store (single canonical projector!)
    // ------------------------------------------------------------------------

    /// Record typed dual-layer `EvidenceRecord` atomically, accumulating `durable_exclusions`
    /// monotonically (a permanent reachability exclusion is NEVER silently dropped!).
    pub fn record_evidence(
        &mut self,
        instance_id: &str,
        emitter_epoch: u64,
        mut record: EvidenceRecord,
        timestamp_ms: u64,
    ) -> Result<u64, LedgerError> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let cur_epoch = check_epoch_exact_tx(&tx, instance_id, emitter_epoch)?;

        // Monotonically union prior durable_exclusions & enforce Terminal immutability (fixes P1 #9)!
        let prev_json: Option<String> = tx
            .query_row(
                "SELECT record_json FROM evidence WHERE instance_id = ?1 AND subject = ?2 AND attribute = ?3",
                params![instance_id, record.subject, record.attribute],
                |r| r.get(0),
            )
            .optional()?;
        if let Some(prev_raw) = prev_json {
            let prev: EvidenceRecord = serde_json::from_str(&prev_raw)?;
            if prev.finality == EvidenceFinality::Terminal
                && (record.finality != EvidenceFinality::Terminal || record.value != prev.value)
            {
                return Err(LedgerError::InvalidTransition(format!(
                    "cannot overwrite Terminal evidence ({}, {}) = `{}` with `{}` ({:?})",
                    record.subject, record.attribute, prev.value, record.value, record.finality
                )));
            }
            let mut merged: BTreeSet<String> = prev.durable_exclusions.into_iter().collect();
            for ex in record.durable_exclusions {
                merged.insert(ex);
            }
            record.durable_exclusions = merged.into_iter().collect();
        } else {
            let dedup: BTreeSet<String> = record.durable_exclusions.into_iter().collect();
            record.durable_exclusions = dedup.into_iter().collect();
        }

        if record.durable_exclusions.contains(&record.value) {
            return Err(LedgerError::InvalidTransition(format!(
                "contradictory evidence: value `{}` is in durable_exclusions",
                record.value
            )));
        }
        if record.finality == EvidenceFinality::SnapshotLeased {
            if record.valid_until_ms.is_none() {
                return Err(LedgerError::InvalidTransition(
                    "SnapshotLeased evidence requires valid_until_ms".into(),
                ));
            }
            let effective_targets = record
                .expiry_targets
                .iter()
                .filter(|v| !record.durable_exclusions.contains(v))
                .count();
            if effective_targets == 0 {
                return Err(LedgerError::InvalidTransition(
                    "SnapshotLeased evidence requires non-empty non-excluded expiry_targets".into(),
                ));
            }
        }

        let rec_val = serde_json::to_value(&record)?;
        let rec_json = serde_json::to_string(&record)?;
        let seq = append_event_tx(
            &tx,
            instance_id,
            None,
            None,
            &JournalEventType::EvidenceRecorded,
            &rec_val,
            cur_epoch,
            timestamp_ms,
        )?;
        tx.execute(
            "INSERT INTO evidence(instance_id, subject, attribute, record_json, updated_seq)
             VALUES (?1, ?2, ?3, ?4, ?5)
             ON CONFLICT(instance_id, subject, attribute)
             DO UPDATE SET record_json = excluded.record_json, updated_seq = excluded.updated_seq",
            params![
                instance_id,
                record.subject,
                record.attribute,
                rec_json,
                checked_i64("updated_seq", seq)?,
            ],
        )?;
        refresh_evidence_hash_tx(&tx, instance_id)?;
        tx.commit()?;
        Ok(seq)
    }

    pub fn get_evidence(
        &self,
        instance_id: &str,
        subject: &str,
        attribute: &str,
    ) -> Result<Option<EvidenceRecord>, LedgerError> {
        let raw: Option<String> = self
            .conn
            .query_row(
                "SELECT record_json FROM evidence WHERE instance_id = ?1 AND subject = ?2 AND attribute = ?3",
                params![instance_id, subject, attribute],
                |r| r.get(0),
            )
            .optional()?;
        raw.map(|s| serde_json::from_str(&s).map_err(LedgerError::from))
            .transpose()
    }

    /// Single canonical dual-layer projection at `now_ms`.
    pub fn project_evidence_at(
        &self,
        instance_id: &str,
        subject: &str,
        attribute: &str,
        now_ms: u64,
    ) -> Result<Option<ProjectedEvidence>, LedgerError> {
        Ok(self
            .get_evidence(instance_id, subject, attribute)?
            .map(|ev| ev.project_at(now_ms)))
    }

    // ------------------------------------------------------------------------
    // Domain-Agnostic Fencing Handoff CAS
    // ------------------------------------------------------------------------

    pub fn capture_handoff_snapshot(
        &mut self,
        instance_id: &str,
    ) -> Result<HandoffSnapshot, LedgerError> {
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Deferred)?;
        let inst = get_instance_conn(&tx, instance_id)?;
        tx.commit()?;
        Ok(HandoffSnapshot {
            ledger_id: self.ledger_id.clone(),
            instance_id: inst.instance_id,
            principal_id: inst.principal_id,
            fencing_epoch: inst.fencing_epoch,
            journal_seq: inst.journal_seq,
            obligation_state_hash: inst.obligation_state_hash,
            evidence_state_hash: inst.evidence_state_hash,
        })
    }

    /// Atomically transfer control from `snapshot.principal_id` to `ticket.to_principal`,
    /// bumping `fencing_epoch = old + 1` ONLY if every snapshot field still matches!
    pub fn try_handoff_cas(
        &mut self,
        ticket: &HandoffTicket,
        timestamp_ms: u64,
    ) -> Result<CasOutcome, LedgerError> {
        if ticket.snapshot.ledger_id != self.ledger_id {
            return Err(LedgerError::SnapshotConflict(format!(
                "ticket ledger `{}` != target ledger `{}`",
                ticket.snapshot.ledger_id, self.ledger_id
            )));
        }
        let snap = &ticket.snapshot;
        let new_epoch = snap.fencing_epoch.checked_add(1).ok_or_else(|| {
            LedgerError::IntegerOverflow("fencing_epoch overflow".into())
        })?;
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let updated = tx.execute(
            "UPDATE instances
                SET principal_id = ?1,
                    fencing_epoch = ?2
              WHERE instance_id = ?3
                AND principal_id = ?4
                AND fencing_epoch = ?5
                AND journal_seq = ?6
                AND obligation_state_hash = ?7
                AND evidence_state_hash = ?8",
            params![
                ticket.to_principal.0,
                checked_i64("new_epoch", new_epoch)?,
                snap.instance_id,
                snap.principal_id.0,
                checked_i64("fencing_epoch", snap.fencing_epoch)?,
                checked_i64("journal_seq", snap.journal_seq)?,
                snap.obligation_state_hash,
                snap.evidence_state_hash,
            ],
        )?;
        if updated == 0 {
            let actual = get_instance_conn(&tx, &snap.instance_id)?;
            tx.commit()?;
            return Ok(CasOutcome::Conflict {
                actual_principal: actual.principal_id,
                actual_epoch: actual.fencing_epoch,
                actual_seq: actual.journal_seq,
                actual_obligation_hash: actual.obligation_state_hash,
                actual_evidence_hash: actual.evidence_state_hash,
            });
        }

        // Advance active Tier-1 resource leases owned by this instance to the new fenced epoch!
        tx.execute(
            "UPDATE resource_leases SET owner_epoch = ?1 WHERE instance_id = ?2",
            params![checked_i64("new_epoch", new_epoch)?, snap.instance_id],
        )?;

        let handoff_seq = append_event_tx(
            &tx,
            &snap.instance_id,
            None,
            None,
            &JournalEventType::HandoffApplied,
            &json!({
                "from_principal": snap.principal_id.0,
                "to_principal": ticket.to_principal.0,
                "new_epoch": new_epoch,
                "evidence_projection_hash": ticket.evidence_projection_hash,
                "assumptions": ticket.assumptions,
            }),
            new_epoch,
            timestamp_ms,
        )?;
        tx.commit()?;
        Ok(CasOutcome::HandedOff {
            new_epoch,
            handoff_seq,
        })
    }

    // ------------------------------------------------------------------------
    // Tier 1: Epistemic Exclusive Borrowing Admission Control (Deadlock-Free!)
    // ------------------------------------------------------------------------

    /// Atomically acquire exclusive leases on ALL `resource_keys` in canonical sorted order
    /// (deadlock-free by construction; fenced by `emitter_epoch`; persisted across crashes!).
    pub fn acquire_resource_leases(
        &mut self,
        instance_id: &str,
        emitter_epoch: u64,
        resource_keys: &[&str],
        held_for_op_key: Option<&str>,
        timestamp_ms: u64,
    ) -> Result<BorrowOutcome, LedgerError> {
        let sorted: Vec<String> = resource_keys
            .iter()
            .map(|s| (*s).to_string())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();

        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let cur_epoch = check_epoch_exact_tx(&tx, instance_id, emitter_epoch)?;

        // Check all keys before mutating so partial acquisition never leaks on contention,
        // and prevent re-entrant overwrite of an unsettled obligation binding (fixes P1 #7)!
        for key in &sorted {
            let holder: Option<(String, i64, Option<String>)> = tx
                .query_row(
                    "SELECT instance_id, owner_epoch, held_for_op_key FROM resource_leases WHERE resource_key = ?1",
                    params![key],
                    |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
                )
                .optional()?;
            if let Some((h_inst, h_epoch_raw, existing_op)) = holder {
                let h_epoch = checked_u64("resource_leases.owner_epoch", h_epoch_raw)?;
                if h_inst != instance_id || h_epoch != cur_epoch {
                    tx.commit()?;
                    return Ok(BorrowOutcome::Contended {
                        resource_key: key.clone(),
                        held_by_instance: h_inst,
                        held_by_epoch: h_epoch,
                    });
                }
                if let Some(ref prev_op) = existing_op
                    && held_for_op_key != Some(prev_op.as_str())
                {
                    let st_json: Option<String> = tx
                        .query_row(
                            "SELECT state_json FROM obligations WHERE instance_id = ?1 AND op_key = ?2",
                            params![instance_id, prev_op],
                            |r| r.get(0),
                        )
                        .optional()?;
                    let still_unsettled = match st_json {
                        None => true,
                        Some(sj) => serde_json::from_str::<ObligationState>(&sj)?.is_unsettled(),
                    };
                    if still_unsettled {
                        return Err(LedgerError::InvalidTransition(format!(
                            "cannot rebind resource `{key}` while bound obligation `{prev_op}` is unsettled"
                        )));
                    }
                }
            }
        }

        for key in &sorted {
            tx.execute(
                "INSERT INTO resource_leases(resource_key, instance_id, owner_epoch, held_for_op_key, acquired_ms)
                 VALUES (?1, ?2, ?3, ?4, ?5)
                 ON CONFLICT(resource_key) DO UPDATE SET
                   owner_epoch = excluded.owner_epoch,
                   held_for_op_key = excluded.held_for_op_key,
                   acquired_ms = excluded.acquired_ms",
                params![
                    key,
                    instance_id,
                    checked_i64("owner_epoch", cur_epoch)?,
                    held_for_op_key,
                    checked_i64("acquired_ms", timestamp_ms)?,
                ],
            )?;
        }
        append_event_tx(
            &tx,
            instance_id,
            None,
            held_for_op_key,
            &JournalEventType::ResourceBorrowed,
            &json!({ "resources": sorted }),
            cur_epoch,
            timestamp_ms,
        )?;
        tx.commit()?;
        Ok(BorrowOutcome::Acquired {
            leased_keys: sorted,
        })
    }

    /// Release exclusive leases held by `(instance_id, emitter_epoch)`.
    /// Refuses release if `held_for_op_key` is still unsettled unless `force_after_escalation` is true.
    pub fn release_resource_leases(
        &mut self,
        instance_id: &str,
        emitter_epoch: u64,
        resource_keys: &[&str],
        timestamp_ms: u64,
    ) -> Result<usize, LedgerError> {
        let sorted: Vec<String> = resource_keys
            .iter()
            .map(|s| (*s).to_string())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let cur_epoch = check_epoch_exact_tx(&tx, instance_id, emitter_epoch)?;

        // Crash-safe invariant: do NOT release a lease whose bound obligation is still unsettled!
        for key in &sorted {
            let bound_op: Option<Option<String>> = tx
                .query_row(
                    "SELECT held_for_op_key FROM resource_leases
                     WHERE resource_key = ?1 AND instance_id = ?2 AND owner_epoch = ?3",
                    params![key, instance_id, checked_i64("owner_epoch", cur_epoch)?],
                    |r| r.get(0),
                )
                .optional()?;
            if let Some(Some(op_key)) = bound_op {
                let st_json: Option<String> = tx
                    .query_row(
                        "SELECT state_json FROM obligations WHERE instance_id = ?1 AND op_key = ?2",
                        params![instance_id, op_key],
                        |r| r.get(0),
                    )
                    .optional()?;
                let sj = st_json.ok_or_else(|| {
                    LedgerError::NotFound(format!(
                        "bound obligation `{op_key}` missing for resource `{key}`"
                    ))
                })?;
                let st: ObligationState = serde_json::from_str(&sj)?;
                if st.is_unsettled() {
                    return Err(LedgerError::InvalidTransition(format!(
                        "cannot release resource `{key}` while bound obligation `{op_key}` is still {st:?}"
                    )));
                }
            }
        }

        let mut released = 0usize;
        for key in &sorted {
            released += tx.execute(
                "DELETE FROM resource_leases
                 WHERE resource_key = ?1 AND instance_id = ?2 AND owner_epoch = ?3",
                params![key, instance_id, checked_i64("owner_epoch", cur_epoch)?],
            )?;
        }
        append_event_tx(
            &tx,
            instance_id,
            None,
            None,
            &JournalEventType::ResourceReleased,
            &json!({ "resources": sorted, "released": released }),
            cur_epoch,
            timestamp_ms,
        )?;
        tx.commit()?;
        Ok(released)
    }

    pub fn list_resource_leases(&self) -> Result<Vec<ResourceLease>, LedgerError> {
        let mut stmt = self.conn.prepare_cached(
            "SELECT resource_key, instance_id, owner_epoch, held_for_op_key, acquired_ms
             FROM resource_leases ORDER BY resource_key ASC",
        )?;
        let rows = stmt.query_map([], |r| {
            Ok((
                r.get::<_, String>(0)?,
                r.get::<_, String>(1)?,
                r.get::<_, i64>(2)?,
                r.get::<_, Option<String>>(3)?,
                r.get::<_, i64>(4)?,
            ))
        })?;
        let mut out = Vec::new();
        for r in rows {
            let (rk, inst, ep, op, acq) = r?;
            out.push(ResourceLease {
                resource_key: rk,
                instance_id: inst,
                owner_epoch: checked_u64("owner_epoch", ep)?,
                held_for_op_key: op,
                acquired_ms: checked_u64("acquired_ms", acq)?,
            });
        }
        Ok(out)
    }

    pub fn list_events(&self, instance_id: &str) -> Result<Vec<JournalEvent>, LedgerError> {
        let mut stmt = self.conn.prepare_cached(
            "SELECT instance_id, seq, attempt_id, op_key, event_type_json, payload_json,
                    emitter_epoch, timestamp_ms
             FROM journal_events WHERE instance_id = ?1 ORDER BY seq ASC",
        )?;
        let rows = stmt.query_map(params![instance_id], |r| {
            Ok((
                r.get::<_, String>(0)?,
                r.get::<_, i64>(1)?,
                r.get::<_, Option<String>>(2)?,
                r.get::<_, Option<String>>(3)?,
                r.get::<_, String>(4)?,
                r.get::<_, String>(5)?,
                r.get::<_, i64>(6)?,
                r.get::<_, i64>(7)?,
            ))
        })?;
        let mut out = Vec::new();
        for row in rows {
            let (inst, seq, att, op_key, et_j, p_j, ep, ts) = row?;
            out.push(JournalEvent {
                instance_id: inst,
                seq: checked_u64("seq", seq)?,
                attempt_id: att.map(AttemptId),
                op_key,
                event_type: serde_json::from_str(&et_j)?,
                payload: serde_json::from_str(&p_j)?,
                emitter_epoch: checked_u64("emitter_epoch", ep)?,
                timestamp_ms: checked_u64("timestamp_ms", ts)?,
            });
        }
        Ok(out)
    }
}

// ============================================================================
// Internal SQLite Transaction Helpers
// ============================================================================

fn check_op_instance_match(instance_id: &str, op_id: &OperationId) -> Result<(), LedgerError> {
    if op_id.instance_id != instance_id {
        return Err(LedgerError::InvalidTransition(format!(
            "OperationId.instance_id `{}` != `{instance_id}`",
            op_id.instance_id
        )));
    }
    Ok(())
}

fn check_epoch_exact_tx(
    conn: &Connection,
    instance_id: &str,
    emitter_epoch: u64,
) -> Result<u64, LedgerError> {
    let cur: i64 = conn
        .query_row(
            "SELECT fencing_epoch FROM instances WHERE instance_id = ?1",
            params![instance_id],
            |r| r.get(0),
        )
        .optional()?
        .ok_or_else(|| LedgerError::NotFound(format!("instance `{instance_id}`")))?;
    let cur_u64 = checked_u64("fencing_epoch", cur)?;
    if emitter_epoch != cur_u64 {
        return Err(LedgerError::FencingRejected {
            emitter_epoch,
            current_epoch: cur_u64,
        });
    }
    Ok(cur_u64)
}

fn alloc_attempt_id_tx(conn: &Connection, instance_id: &str) -> Result<AttemptId, LedgerError> {
    let next_seq: i64 = conn.query_row(
        "UPDATE instances SET next_attempt_seq = next_attempt_seq + 1
         WHERE instance_id = ?1 RETURNING next_attempt_seq",
        params![instance_id],
        |r| r.get(0),
    )?;
    Ok(AttemptId(format!("{instance_id}:att:{next_seq}")))
}

#[allow(clippy::too_many_arguments)]
fn append_event_tx(
    conn: &Connection,
    instance_id: &str,
    attempt_id: Option<&AttemptId>,
    op_key: Option<&str>,
    event_type: &JournalEventType,
    payload: &Value,
    emitter_epoch: u64,
    timestamp_ms: u64,
) -> Result<u64, LedgerError> {
    let seq: i64 = conn.query_row(
        "UPDATE instances SET journal_seq = journal_seq + 1
         WHERE instance_id = ?1 RETURNING journal_seq",
        params![instance_id],
        |r| r.get(0),
    )?;
    conn.execute(
        "INSERT INTO journal_events(
            instance_id, seq, attempt_id, op_key, event_type_json, payload_json,
            emitter_epoch, timestamp_ms
         ) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)",
        params![
            instance_id,
            seq,
            attempt_id.map(|a| a.0.as_str()),
            op_key,
            serde_json::to_string(event_type)?,
            serde_json::to_string(payload)?,
            checked_i64("emitter_epoch", emitter_epoch)?,
            checked_i64("timestamp_ms", timestamp_ms)?,
        ],
    )?;
    Ok(seq as u64)
}

fn get_instance_conn(conn: &Connection, instance_id: &str) -> Result<InstanceRow, LedgerError> {
    type RawInst = (String, String, i64, i64, i64, String, String, String);
    let raw: Option<RawInst> = conn
        .query_row(
            "SELECT instance_id, principal_id, fencing_epoch, journal_seq, next_attempt_seq,
                    obligation_state_hash, evidence_state_hash, status
             FROM instances WHERE instance_id = ?1",
            params![instance_id],
            |r| {
                Ok((
                    r.get(0)?,
                    r.get(1)?,
                    r.get(2)?,
                    r.get(3)?,
                    r.get(4)?,
                    r.get(5)?,
                    r.get(6)?,
                    r.get(7)?,
                ))
            },
        )
        .optional()?;
    let (id, principal, epoch, seq, next_att, obl_h, ev_h, status) =
        raw.ok_or_else(|| LedgerError::NotFound(format!("instance `{instance_id}`")))?;
    Ok(InstanceRow {
        instance_id: id,
        principal_id: PrincipalId(principal),
        fencing_epoch: checked_u64("fencing_epoch", epoch)?,
        journal_seq: checked_u64("journal_seq", seq)?,
        next_attempt_seq: checked_u64("next_attempt_seq", next_att)?,
        obligation_state_hash: obl_h,
        evidence_state_hash: ev_h,
        status,
    })
}

fn refresh_obligation_hash_tx(conn: &Connection, instance_id: &str) -> Result<(), LedgerError> {
    let mut hasher = blake3::Hasher::new();
    {
        let mut stmt = conn.prepare_cached(
            "SELECT op_key, state_json, external_status_json, input_digest, dedup_key, last_attempt_id
             FROM obligations WHERE instance_id = ?1 ORDER BY op_key ASC",
        )?;
        let mut rows = stmt.query(params![instance_id])?;
        while let Some(r) = rows.next()? {
            let op_key: String = r.get(0)?;
            let st: String = r.get(1)?;
            let ext: String = r.get(2)?;
            let dig: String = r.get(3)?;
            let dk: Option<String> = r.get(4)?;
            let latt: Option<String> = r.get(5)?;
            let bytes = serde_json::to_vec(&(&op_key, &st, &ext, &dig, &dk, &latt))?;
            hasher.update(&(bytes.len() as u64).to_le_bytes());
            hasher.update(&bytes);
        }
    }
    hasher.update(b"|OUTBOX|");
    {
        let mut stmt = conn.prepare_cached(
            "SELECT attempt_id, op_key, status, receipt_kind
             FROM outbox WHERE instance_id = ?1 ORDER BY attempt_id ASC",
        )?;
        let mut rows = stmt.query(params![instance_id])?;
        while let Some(r) = rows.next()? {
            let att: String = r.get(0)?;
            let op_key: String = r.get(1)?;
            let status: String = r.get(2)?;
            let rkind: Option<String> = r.get(3)?;
            let bytes = serde_json::to_vec(&(&att, &op_key, &status, &rkind))?;
            hasher.update(&(bytes.len() as u64).to_le_bytes());
            hasher.update(&bytes);
        }
    }
    let hash = hasher.finalize().to_hex().to_string();
    conn.execute(
        "UPDATE instances SET obligation_state_hash = ?1 WHERE instance_id = ?2",
        params![hash, instance_id],
    )?;
    Ok(())
}

fn refresh_evidence_hash_tx(conn: &Connection, instance_id: &str) -> Result<(), LedgerError> {
    let mut hasher = blake3::Hasher::new();
    {
        let mut stmt = conn.prepare_cached(
            "SELECT subject, attribute, record_json
             FROM evidence WHERE instance_id = ?1 ORDER BY subject ASC, attribute ASC",
        )?;
        let mut rows = stmt.query(params![instance_id])?;
        while let Some(r) = rows.next()? {
            let subj: String = r.get(0)?;
            let attr: String = r.get(1)?;
            let rec: String = r.get(2)?;
            let bytes = serde_json::to_vec(&(&subj, &attr, &rec))?;
            hasher.update(&(bytes.len() as u64).to_le_bytes());
            hasher.update(&bytes);
        }
    }
    let hash = hasher.finalize().to_hex().to_string();
    conn.execute(
        "UPDATE instances SET evidence_state_hash = ?1 WHERE instance_id = ?2",
        params![hash, instance_id],
    )?;
    Ok(())
}

fn create_exclusive_temp_dir() -> Result<PathBuf, LedgerError> {
    let base = std::env::temp_dir();
    let pid = std::process::id();
    for _ in 0..32u64 {
        let seq = TEMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = base.join(format!("mneme-ro-snap-{pid}-{nanos}-{seq}"));
        match std::fs::create_dir(&dir) {
            Ok(()) => {
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    let _ = std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700));
                }
                return Ok(dir);
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(LedgerError::Sql(format!("create temp dir: {e}"))),
        }
    }
    Err(LedgerError::Sql("exhausted temp dir attempts".into()))
}
