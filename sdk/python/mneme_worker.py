#!/usr/bin/env python3
"""Mneme Polyglot Worker SDK for Python (zero third-party dependencies, Python 3.10+).

Wire protocol: strict UTF-8 NDJSON over binary `sys.stdin.buffer` / `sys.stdout.buffer`
(avoids Windows code-page and CRLF translation bugs). All diagnostics go strictly to `sys.stderr`.
"""

from __future__ import annotations

import json
import queue
import struct
import sys
import threading
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

MAX_NDJSON_LINE_BYTES = 1024 * 1024
I64_MIN = -(1 << 63)
I64_MAX = (1 << 63) - 1
U32_MAX = (1 << 32) - 1
U64_MAX = (1 << 64) - 1
_MAX_FALLBACK_REASON_BYTES = 512

# ---------------------------------------------------------------------------
# Zero-dependency standard BLAKE3 (256-bit) for cryptographic blob integrity (P1-11)
# ---------------------------------------------------------------------------

_B3_IV = (
    0x6A09E667,
    0xBB67AE85,
    0x3C6EF372,
    0xA54FF53A,
    0x510E527F,
    0x9B05688C,
    0x1F83D9AB,
    0x5BE0CD19,
)
_B3_PERM = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
_B3_CHUNK_START = 1
_B3_CHUNK_END = 2
_B3_PARENT = 4
_B3_ROOT = 8


def _b3_rotr32(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & 0xFFFFFFFF)) & 0xFFFFFFFF


def _b3_g(st: list[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    st[a] = (st[a] + st[b] + mx) & 0xFFFFFFFF
    st[d] = _b3_rotr32(st[d] ^ st[a], 16)
    st[c] = (st[c] + st[d]) & 0xFFFFFFFF
    st[b] = _b3_rotr32(st[b] ^ st[c], 12)
    st[a] = (st[a] + st[b] + my) & 0xFFFFFFFF
    st[d] = _b3_rotr32(st[d] ^ st[a], 8)
    st[c] = (st[c] + st[d]) & 0xFFFFFFFF
    st[b] = _b3_rotr32(st[b] ^ st[c], 7)


def _b3_compress(
    cv: list[int], block_words: list[int], counter: int, block_len: int, flags: int
) -> list[int]:
    st = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        _B3_IV[0],
        _B3_IV[1],
        _B3_IV[2],
        _B3_IV[3],
        counter & 0xFFFFFFFF,
        (counter >> 32) & 0xFFFFFFFF,
        block_len,
        flags,
    ]
    m = list(block_words)
    for r in range(7):
        _b3_g(st, 0, 4, 8, 12, m[0], m[1])
        _b3_g(st, 1, 5, 9, 13, m[2], m[3])
        _b3_g(st, 2, 6, 10, 14, m[4], m[5])
        _b3_g(st, 3, 7, 11, 15, m[6], m[7])
        _b3_g(st, 0, 5, 10, 15, m[8], m[9])
        _b3_g(st, 1, 6, 11, 12, m[10], m[11])
        _b3_g(st, 2, 7, 8, 13, m[12], m[13])
        _b3_g(st, 3, 4, 9, 14, m[14], m[15])
        if r < 6:
            m = [m[p] for p in _B3_PERM]
    for i in range(8):
        st[i] ^= st[i + 8]
        st[i + 8] ^= cv[i]
    return st


import importlib as _importlib

try:
    _native_blake3: Any = _importlib.import_module("blake3").blake3
except (ImportError, AttributeError):
    _native_blake3 = None


def blake3_hex(data: bytes) -> str:
    """Compute canonical 64-char lowercase hex BLAKE3 digest.

    Uses the native `blake3` extension when installed (~1,000x faster on large blobs),
    falling back transparently to the built-in zero-dependency pure-Python implementation.
    """
    if _native_blake3 is not None:
        return str(_native_blake3(data).hexdigest())
    n = len(data)
    if n <= 1024:
        cv = list(_B3_IV)
        pos = 0
        blocks_compressed = 0
        while True:
            blk = data[pos : pos + 64]
            blen = len(blk)
            padded = blk + b"\x00" * (64 - blen)
            words = list(struct.unpack("<16I", padded))
            is_first = blocks_compressed == 0
            is_last = pos + 64 >= n
            flags = (_B3_CHUNK_START if is_first else 0) | (
                (_B3_CHUNK_END | _B3_ROOT) if is_last else 0
            )
            out = _b3_compress(cv, words, 0, blen, flags)
            if is_last:
                return struct.pack("<8I", *out[:8]).hex()
            cv = out[:8]
            pos += 64
            blocks_compressed += 1

    cv_stack: list[list[int]] = []
    chunk_counter = 0
    offset = 0
    while offset < n:
        chunk = data[offset : offset + 1024]
        offset += len(chunk)
        is_last_chunk = offset >= n
        cv = list(_B3_IV)
        cpos = 0
        bidx = 0
        while True:
            blk = chunk[cpos : cpos + 64]
            blen = len(blk)
            padded = blk + b"\x00" * (64 - blen)
            words = list(struct.unpack("<16I", padded))
            is_first = bidx == 0
            is_last_blk = cpos + 64 >= len(chunk)
            flags = (_B3_CHUNK_START if is_first else 0) | (
                _B3_CHUNK_END if is_last_blk else 0
            )
            out = _b3_compress(cv, words, chunk_counter, blen, flags)
            cv = out[:8]
            if is_last_blk:
                break
            cpos += 64
            bidx += 1

        chunk_counter += 1
        if not is_last_chunk:
            total = chunk_counter
            while (total & 1) == 0:
                left = cv_stack.pop()
                cv = _b3_compress(list(_B3_IV), left + cv, 0, 64, _B3_PARENT)[:8]
                total >>= 1
            cv_stack.append(cv)
        else:
            while len(cv_stack) > 1:
                left = cv_stack.pop()
                cv = _b3_compress(list(_B3_IV), left + cv, 0, 64, _B3_PARENT)[:8]
            left = cv_stack.pop()
            root = _b3_compress(list(_B3_IV), left + cv, 0, 64, _B3_PARENT | _B3_ROOT)
            return struct.pack("<8I", *root[:8]).hex()
    raise AssertionError("unreachable")


# ---------------------------------------------------------------------------
# Strict Mneme `Val` JSON marshaling & validation (exact match with `crate::ir::Val`)
# ---------------------------------------------------------------------------


def _require_i64(n: Any, ctx: str = "Val::Int") -> int:
    if type(n) is not int:
        raise TypeError(f"{ctx} requires exact Python int (not {type(n).__name__})")
    if n < I64_MIN or n > I64_MAX:
        raise ValueError(f"{ctx} out of signed 64-bit range: {n}")
    return n


def _require_u64(n: Any, ctx: str) -> int:
    if type(n) is not int:
        raise TypeError(f"{ctx} requires exact Python int (not {type(n).__name__})")
    if n < 0 or n > U64_MAX:
        raise ValueError(f"{ctx} out of unsigned 64-bit range: {n}")
    return n


def _require_u32(n: Any, ctx: str) -> int:
    if type(n) is not int:
        raise TypeError(f"{ctx} requires exact Python int (not {type(n).__name__})")
    if n < 0 or n > U32_MAX:
        raise ValueError(f"{ctx} out of unsigned 32-bit range: {n}")
    return n


def _require_str(s: Any, ctx: str) -> str:
    if type(s) is not str:
        raise TypeError(f"{ctx} requires str (not {type(s).__name__})")
    if any(0xD800 <= ord(ch) <= 0xDFFF for ch in s):
        raise ValueError(f"{ctx} contains lone UTF-16 surrogate (invalid UTF-8 JSON)")
    return s


def _require_bool(b: Any, ctx: str) -> bool:
    if type(b) is not bool:
        raise TypeError(f"{ctx} requires bool (not {type(b).__name__})")
    return b


def _validate_op_id(op_id: Any, ctx: str = "OperationId") -> dict[str, str]:
    if not isinstance(op_id, dict):
        raise TypeError(f"{ctx} must be a dict")
    return {
        "instance_id": _require_str(op_id.get("instance_id"), f"{ctx}.instance_id"),
        "namespace": _require_str(op_id.get("namespace"), f"{ctx}.namespace"),
        "business_key": _require_str(op_id.get("business_key"), f"{ctx}.business_key"),
    }


def _validate_blob_ref(bref: Any, ctx: str = "BlobRef") -> dict[str, Any]:
    if not isinstance(bref, dict):
        raise TypeError(f"{ctx} must be a dict")
    h = _require_str(bref.get("blake3"), f"{ctx}.blake3")
    if len(h) != 64 or any(c not in "0123456789abcdef" for c in h):
        raise ValueError(f"{ctx}.blake3 must be 64-char lowercase hex")
    return {
        "blake3": h,
        "len_bytes": _require_u64(bref.get("len_bytes"), f"{ctx}.len_bytes"),
        "encoding": _require_str(bref.get("encoding"), f"{ctx}.encoding"),
        "retention_ms": _require_u64(bref.get("retention_ms"), f"{ctx}.retention_ms"),
    }


def val_unit() -> str:
    return "Unit"


def val_bool(b: bool) -> dict[str, bool]:
    return {"Bool": _require_bool(b, "val_bool")}


def val_int(n: int) -> dict[str, int]:
    return {"Int": _require_i64(n, "val_int")}


def val_str(s: str) -> dict[str, str]:
    return {"Str": _require_str(s, "val_str")}


def val_list(items: list[Any]) -> dict[str, list[Any]]:
    if not isinstance(items, list):
        raise TypeError("val_list requires list")
    return {"List": [validate_val(x) for x in items]}


def val_record(mapping: dict[str, Any]) -> dict[str, dict[str, Any]]:
    if not isinstance(mapping, dict):
        raise TypeError("val_record requires dict")
    out: dict[str, Any] = {}
    for k, v in mapping.items():
        if type(k) is not str:
            raise TypeError(f"val_record keys must be str (got {type(k).__name__})")
        out[k] = validate_val(v)
    return {"Record": out}


def val_ok(inner: Any) -> dict[str, Any]:
    return {"ResultOk": validate_val(inner)}


def val_err(inner: Any) -> dict[str, Any]:
    return {"ResultErr": validate_val(inner)}


def val_variant(tag: str, payload: Any) -> dict[str, Any]:
    return {
        "Variant": {
            "tag": _require_str(tag, "val_variant.tag"),
            "payload": validate_val(payload),
        }
    }


def val_op_ref(instance_id: str, namespace: str, business_key: str) -> dict[str, Any]:
    return {
        "OpRef": {
            "instance_id": _require_str(instance_id, "val_op_ref.instance_id"),
            "namespace": _require_str(namespace, "val_op_ref.namespace"),
            "business_key": _require_str(business_key, "val_op_ref.business_key"),
        }
    }


def val_outcome_committed(inner: Any) -> dict[str, Any]:
    return {"Outcome": {"Committed": validate_val(inner)}}


def val_outcome_failed(inner: Any) -> dict[str, Any]:
    return {"Outcome": {"Failed": validate_val(inner)}}


def val_outcome_unknown(op_id: dict[str, str]) -> dict[str, Any]:
    return {"Outcome": {"Unknown": _validate_op_id(op_id, "val_outcome_unknown")}}


def validate_val(val: Any, _depth: int = 0) -> Any:
    """Recursively validate that `val` is a well-typed Mneme `Val` wire representation."""
    if _depth > 64:
        raise ValueError("Val nesting depth exceeds 64")
    if val == "Unit":
        return "Unit"
    if not isinstance(val, dict) or len(val) != 1:
        raise TypeError(f"invalid Mneme Val wire structure: {type(val).__name__}")
    ((tag, inner),) = val.items()
    if tag == "Bool":
        return {"Bool": _require_bool(inner, "Val::Bool")}
    if tag == "Int":
        return {"Int": _require_i64(inner, "Val::Int")}
    if tag == "Str":
        return {"Str": _require_str(inner, "Val::Str")}
    if tag == "List":
        if not isinstance(inner, list):
            raise TypeError("Val::List payload must be list")
        return {"List": [validate_val(x, _depth + 1) for x in inner]}
    if tag == "Record":
        if not isinstance(inner, dict):
            raise TypeError("Val::Record payload must be dict")
        rec: dict[str, Any] = {}
        for k, v in inner.items():
            if type(k) is not str:
                raise TypeError(f"Val::Record key must be str (got {type(k).__name__})")
            rec[k] = validate_val(v, _depth + 1)
        return {"Record": rec}
    if tag == "ResultOk":
        return {"ResultOk": validate_val(inner, _depth + 1)}
    if tag == "ResultErr":
        return {"ResultErr": validate_val(inner, _depth + 1)}
    if tag == "Variant":
        if not isinstance(inner, dict):
            raise TypeError("Val::Variant payload must be dict")
        return {
            "Variant": {
                "tag": _require_str(inner.get("tag"), "Val::Variant.tag"),
                "payload": validate_val(inner.get("payload"), _depth + 1),
            }
        }
    if tag == "OpRef":
        return {"OpRef": _validate_op_id(inner, "Val::OpRef")}
    if tag == "Outcome":
        if not isinstance(inner, dict) or len(inner) != 1:
            raise TypeError("Val::Outcome must be single-key dict")
        ((otag, oinner),) = inner.items()
        if otag == "Committed":
            return {"Outcome": {"Committed": validate_val(oinner, _depth + 1)}}
        if otag == "Failed":
            return {"Outcome": {"Failed": validate_val(oinner, _depth + 1)}}
        if otag == "Unknown":
            return {"Outcome": {"Unknown": _validate_op_id(oinner, "Outcome::Unknown")}}
        raise ValueError(f"unknown Outcome tag: {otag}")
    raise ValueError(f"unknown Mneme Val tag: {tag}")


@dataclass(frozen=True)
class TaggedVal:
    """Preserves Mneme tagged values (`OpRef`, `Outcome`, `Variant`, `ResultOk`, `ResultErr`) across roundtrips."""

    raw: dict[str, Any]


@dataclass(frozen=True)
class CompletedResult:
    """Optional return wrapper allowing a handler to attach verified `blob_refs` alongside `output`."""

    output: Any
    blob_refs: list[dict[str, Any]] = field(default_factory=list)


def to_val(obj: Any) -> Any:
    """Convert a plain Python primitive/list/dict (or TaggedVal) into a validated Mneme `Val`."""
    if isinstance(obj, TaggedVal):
        return validate_val(obj.raw)
    if obj is None:
        return val_unit()
    if type(obj) is bool:
        return val_bool(obj)
    if type(obj) is int:
        return val_int(obj)
    if type(obj) is str:
        return val_str(obj)
    if isinstance(obj, list):
        return val_list([to_val(x) for x in obj])
    if isinstance(obj, dict):
        rec: dict[str, Any] = {}
        for k, v in obj.items():
            if type(k) is not str:
                raise TypeError(
                    f"Mneme Record keys must be str (got {type(k).__name__}: {k!r})"
                )
            rec[k] = to_val(v)
        return {"Record": rec}
    raise TypeError(f"unsupported Python type for Mneme Val: {type(obj).__name__}")


def from_val(val: Any) -> Any:
    """Convert a Mneme tagged `Val` JSON object into plain Python values (preserving tagged handles)."""
    if val == "Unit":
        return None
    if isinstance(val, dict) and len(val) == 1:
        if "Bool" in val:
            return _require_bool(val["Bool"], "Val::Bool")
        if "Int" in val:
            return _require_i64(val["Int"], "Val::Int")
        if "Str" in val:
            return _require_str(val["Str"], "Val::Str")
        if "List" in val:
            return [from_val(x) for x in val["List"]]
        if "Record" in val:
            return {k: from_val(v) for k, v in val["Record"].items()}
        if (
            "ResultOk" in val
            or "ResultErr" in val
            or "Variant" in val
            or "OpRef" in val
            or "Outcome" in val
        ):
            return TaggedVal(validate_val(val))
    raise TypeError(f"invalid Mneme Val: {val!r}")


# ---------------------------------------------------------------------------
# Typed Invocation Context & Worker Errors
# ---------------------------------------------------------------------------


class WorkerFailedError(Exception):
    """Raise ONLY when the handler definitively proved NO external side effect occurred."""

    def __init__(self, error_val: Any):
        validated = validate_val(error_val)
        super().__init__(str(validated))
        self.error_val = validated


class WorkerUnknownError(Exception):
    """Raise when external effect outcome is uncertain (emits `WorkerMessage::Unknown`)."""

    def __init__(self, reason: str):
        super().__init__(reason)
        self.reason = str(reason)


@dataclass
class InvokeContext:
    attempt_id: str
    instance_id: str
    op_id: dict[str, str]
    effect_id: str
    contract_ver: int
    fencing_epoch: int
    dedup_key: str | None
    deadline_ms: int
    input_val: Any
    blob_refs: list[dict[str, Any]]
    _emit_fn: Callable[[dict[str, Any]], None] = field(repr=False)
    _cancel_event: threading.Event = field(repr=False)
    _stream_last_seq: dict[str, int] = field(default_factory=dict, repr=False)
    _stream_finalized: set[str] = field(default_factory=set, repr=False)

    @property
    def input(self) -> Any:
        return from_val(self.input_val)

    def is_cancelled(self) -> bool:
        return self._cancel_event.is_set()

    def wait_cancel(self, timeout: float | None = None) -> bool:
        """Cooperative wait that returns True as soon as `CancelRequested` arrives."""
        return self._cancel_event.wait(timeout=timeout)

    def read_blob(self, blob_dir: str | Path, bref: dict[str, Any]) -> bytes:
        """Safely read a content-addressed blob verifying symlinks, len_bytes, AND cryptographic BLAKE3 (P1-11!)."""
        checked = _validate_blob_ref(bref, "read_blob")
        root = Path(blob_dir)
        if root.is_symlink() or not root.is_dir():
            raise ValueError(f"blob_dir must be a real directory: {root}")
        target = root / f"{checked['blake3']}.blob"
        if target.is_symlink() or not target.is_file():
            raise FileNotFoundError(
                f"blob not found or symlink rejected: {checked['blake3']}"
            )
        data = target.read_bytes()
        if len(data) != checked["len_bytes"]:
            raise ValueError(
                f"blob len_bytes mismatch for {checked['blake3']}: expected {checked['len_bytes']}, got {len(data)}"
            )
        actual_hash = blake3_hex(data)
        if actual_hash != checked["blake3"]:
            raise ValueError(
                f"blob BLAKE3 integrity mismatch: expected {checked['blake3']}, got {actual_hash}"
            )
        return data

    def emit_event(
        self,
        payload_val: Any,
        *,
        stream_id: str | None = "stdout",
        chunk_seq: int | None = None,
        decision_bearing: bool = False,
        is_final: bool = False,
        truncated: bool = False,
    ) -> None:
        if stream_id is not None and type(stream_id) is not str:
            raise TypeError("stream_id must be str or None")
        sid = stream_id if stream_id is not None else "default"
        if sid in self._stream_finalized:
            raise ValueError(f"stream `{sid}` is already finalized")
        if chunk_seq is None:
            if sid in self._stream_last_seq:
                if self._stream_last_seq[sid] >= U64_MAX:
                    raise ValueError(
                        f"STREAM_SEQ_OVERFLOW on `{sid}`: cannot exceed u64::MAX"
                    )
                seq = self._stream_last_seq[sid] + 1
            else:
                seq = 0
        else:
            seq = _require_u64(chunk_seq, "emit_event.chunk_seq")
            if sid in self._stream_last_seq and seq <= self._stream_last_seq[sid]:
                raise ValueError(
                    f"STREAM_NON_MONOTONIC_SEQ on `{sid}`: last={self._stream_last_seq[sid]}, got={seq}"
                )
        validated_payload = validate_val(payload_val)
        _require_bool(decision_bearing, "decision_bearing")
        _require_bool(is_final, "is_final")
        _require_bool(truncated, "truncated")

        self._emit_fn(
            {
                "msg_type": "Event",
                "correlation_id": self.attempt_id,
                "instance_id": self.instance_id,
                "emitter_epoch": self.fencing_epoch,
                "stream_id": stream_id,
                "chunk_seq": seq,
                "decision_bearing": decision_bearing,
                "is_final": is_final,
                "truncated": truncated,
                "payload": validated_payload,
            }
        )
        self._stream_last_seq[sid] = seq
        if is_final:
            self._stream_finalized.add(sid)


# ---------------------------------------------------------------------------
# MnemeWorker Runtime Loop (binary UTF-8 NDJSON + concurrent cancel reader)
# ---------------------------------------------------------------------------

HandlerFn = Callable[[InvokeContext], Any]
_EOF_SENTINEL = object()


def _truncate_utf8(text: str, max_bytes: int) -> str:
    # Always round-trip through UTF-8 replace so lone surrogates (e.g. "\ud800") NEVER raise UnicodeEncodeError (P0-01!).
    raw = text.encode("utf-8", errors="replace")
    if len(raw) > max_bytes:
        raw = raw[:max_bytes]
    return raw.decode("utf-8", errors="ignore")


def _safe_exc_text(exc: BaseException) -> str:
    try:
        return f"PYTHON_EXCEPTION:{type(exc).__name__}:{exc}"
    except Exception:  # noqa: BLE001
        return f"PYTHON_EXCEPTION:{type(exc).__name__}:<unprintable>"


class MnemeWorker:
    """Zero-dependency Mneme stdio NDJSON worker with cooperative cancellation."""

    def __init__(self) -> None:
        self._handlers: dict[str, HandlerFn] = {}
        self._lock = threading.Lock()
        self._pending_cancels: dict[tuple[str, str, int], None] = {}
        self._active_cancel_events: dict[tuple[str, str, int], threading.Event] = {}
        self._dedup_cache: dict[tuple[str, str], Any] = {}
        self._send_lock = threading.Lock()

    def effect(self, effect_id: str) -> Callable[[HandlerFn], HandlerFn]:
        def decorator(fn: HandlerFn) -> HandlerFn:
            self._handlers[effect_id] = fn
            return fn

        return decorator

    def register(self, effect_id: str, fn: HandlerFn) -> None:
        self._handlers[effect_id] = fn

    def idempotent_get_or_run(
        self,
        ctx: InvokeContext,
        fn: Callable[[], Any],
    ) -> Any:
        """Execute `fn()` at most once per `(effect_id, dedup_key)` and replay cached result."""
        if ctx.dedup_key is not None:
            cache_key = (ctx.effect_id, ctx.dedup_key)
            if cache_key in self._dedup_cache:
                return self._dedup_cache[cache_key]
            out = fn()
            self._dedup_cache[cache_key] = out
            return out
        return fn()

    def _send(self, msg: dict[str, Any]) -> None:
        raw = (
            json.dumps(msg, separators=(",", ":"), ensure_ascii=False, allow_nan=False)
            + "\n"
        ).encode("utf-8")
        if len(raw) > MAX_NDJSON_LINE_BYTES:
            raise ValueError(
                f"outbound NDJSON line exceeds {MAX_NDJSON_LINE_BYTES} bytes ({len(raw)})"
            )
        with self._send_lock:
            sys.stdout.buffer.write(raw)
            sys.stdout.buffer.flush()

    def _send_bounded_unknown(
        self, attempt_id: str, instance_id: str, emitter_epoch: int, reason: str
    ) -> None:
        # Compute exact remaining byte budget after envelope metadata so fallback NEVER exceeds cap or crashes (P0-01!).
        base_msg = {
            "msg_type": "Unknown",
            "attempt_id": attempt_id,
            "instance_id": instance_id,
            "emitter_epoch": emitter_epoch,
            "reason": "",
        }
        base_raw = (
            json.dumps(
                base_msg, separators=(",", ":"), ensure_ascii=False, allow_nan=False
            )
            + "\n"
        ).encode("utf-8")
        if len(base_raw) > MAX_NDJSON_LINE_BYTES:
            print(
                f"mneme_worker: cannot emit fallback Unknown (envelope metadata alone is {len(base_raw)}B > {MAX_NDJSON_LINE_BYTES}B)",
                file=sys.stderr,
            )
            return
        budget = min(_MAX_FALLBACK_REASON_BYTES, MAX_NDJSON_LINE_BYTES - len(base_raw))
        candidate = _truncate_utf8(reason, budget)
        while True:
            msg = {
                "msg_type": "Unknown",
                "attempt_id": attempt_id,
                "instance_id": instance_id,
                "emitter_epoch": emitter_epoch,
                "reason": candidate,
            }
            raw = (
                json.dumps(
                    msg, separators=(",", ":"), ensure_ascii=False, allow_nan=False
                )
                + "\n"
            ).encode("utf-8")
            if len(raw) <= MAX_NDJSON_LINE_BYTES:
                with self._send_lock:
                    sys.stdout.buffer.write(raw)
                    sys.stdout.buffer.flush()
                return
            if not candidate:
                return
            candidate = candidate[: len(candidate) // 2]

    def _record_cancel(self, instance_id: str, attempt_id: str, epoch: int) -> None:
        key = (instance_id, attempt_id, epoch)
        with self._lock:
            ev = self._active_cancel_events.get(key)
            if ev is not None:
                ev.set()
            else:
                # Never silently evict pending cancellations (P1-07!)
                self._pending_cancels[key] = None

    def _parse_invoke_context(
        self, msg: dict[str, Any], cancel_ev: threading.Event
    ) -> InvokeContext:
        attempt_id = _require_str(msg.get("attempt_id"), "Invoke.attempt_id")
        instance_id = _require_str(msg.get("instance_id"), "Invoke.instance_id")
        op_id = _validate_op_id(msg.get("op_id"), "Invoke.op_id")
        effect_id = _require_str(msg.get("effect_id"), "Invoke.effect_id")
        contract_ver = _require_u32(msg.get("contract_ver"), "Invoke.contract_ver")
        fencing_epoch = _require_u64(msg.get("fencing_epoch"), "Invoke.fencing_epoch")
        dedup_raw = msg.get("dedup_key")
        if dedup_raw is not None and type(dedup_raw) is not str:
            raise TypeError("Invoke.dedup_key must be str or None")
        deadline_ms = _require_u64(msg.get("deadline_ms"), "Invoke.deadline_ms")
        input_val = validate_val(msg.get("input"))
        raw_blobs = msg.get("blob_refs", [])
        if not isinstance(raw_blobs, list):
            raise TypeError("Invoke.blob_refs must be list")
        blob_refs = [_validate_blob_ref(b, "Invoke.blob_refs[]") for b in raw_blobs]
        return InvokeContext(
            attempt_id=attempt_id,
            instance_id=instance_id,
            op_id=op_id,
            effect_id=effect_id,
            contract_ver=contract_ver,
            fencing_epoch=fencing_epoch,
            dedup_key=dedup_raw,
            deadline_ms=deadline_ms,
            input_val=input_val,
            blob_refs=blob_refs,
            _emit_fn=self._send,
            _cancel_event=cancel_ev,
        )

    def _reader_loop(self, invoke_queue: queue.Queue[Any]) -> None:
        stdin_buf = sys.stdin.buffer
        try:
            while True:
                line = stdin_buf.readline(MAX_NDJSON_LINE_BYTES + 1)
                if not line:
                    break
                if len(line) > MAX_NDJSON_LINE_BYTES or (
                    len(line) == MAX_NDJSON_LINE_BYTES and not line.endswith(b"\n")
                ):
                    # Drain oversized frame cleanly in O(1) memory without crashing loop (P1-10)
                    if not line.endswith(b"\n"):
                        while True:
                            chunk = stdin_buf.readline(65536)
                            if not chunk or chunk.endswith(b"\n"):
                                break
                    print(
                        f"mneme_worker: inbound line exceeded {MAX_NDJSON_LINE_BYTES} bytes",
                        file=sys.stderr,
                    )
                    continue
                try:
                    text = line.decode("utf-8", errors="strict").rstrip("\r\n")
                except UnicodeDecodeError as exc:
                    print(f"mneme_worker: invalid UTF-8: {exc}", file=sys.stderr)
                    continue
                if not text.strip():
                    continue
                try:
                    msg = json.loads(text)
                except (json.JSONDecodeError, ValueError, RecursionError) as exc:
                    print(f"mneme_worker: invalid JSON: {exc}", file=sys.stderr)
                    continue
                if not isinstance(msg, dict):
                    print("mneme_worker: envelope must be JSON object", file=sys.stderr)
                    continue

                try:
                    msg_type = msg.get("msg_type")
                    if msg_type == "CancelRequested":
                        aid = _require_str(
                            msg.get("attempt_id"), "CancelRequested.attempt_id"
                        )
                        iid = _require_str(
                            msg.get("instance_id"), "CancelRequested.instance_id"
                        )
                        ep = _require_u64(
                            msg.get("emitter_epoch"), "CancelRequested.emitter_epoch"
                        )
                        self._record_cancel(iid, aid, ep)
                        continue
                    if msg_type == "Invoke":
                        invoke_queue.put(msg)
                    else:
                        print(
                            f"mneme_worker: ignoring unexpected msg_type={msg_type!r}",
                            file=sys.stderr,
                        )
                except Exception as exc:  # noqa: BLE001
                    print(
                        f"mneme_worker: invalid message envelope: {exc}",
                        file=sys.stderr,
                    )
                    continue
        finally:
            invoke_queue.put(_EOF_SENTINEL)

    def serve_forever(self) -> None:
        invoke_queue: queue.Queue[Any] = queue.Queue()
        reader = threading.Thread(
            target=self._reader_loop,
            args=(invoke_queue,),
            name="mneme-stdin-reader",
            daemon=True,
        )
        reader.start()

        while True:
            item = invoke_queue.get()
            if item is _EOF_SENTINEL:
                break
            msg: dict[str, Any] = item
            cancel_ev = threading.Event()
            try:
                ctx = self._parse_invoke_context(msg, cancel_ev)
            except (TypeError, ValueError, KeyError) as exc:
                print(
                    f"mneme_worker: malformed Invoke envelope: {exc}", file=sys.stderr
                )
                continue

            key = (ctx.instance_id, ctx.attempt_id, ctx.fencing_epoch)
            pre_cancelled = False
            with self._lock:
                if key in self._pending_cancels:
                    self._pending_cancels.pop(key, None)
                    pre_cancelled = True
                else:
                    self._active_cancel_events[key] = cancel_ev

            try:
                if pre_cancelled:
                    try:
                        self._send(
                            {
                                "msg_type": "Failed",
                                "attempt_id": ctx.attempt_id,
                                "instance_id": ctx.instance_id,
                                "emitter_epoch": ctx.fencing_epoch,
                                "error": val_str("CANCELLED"),
                            }
                        )
                    except Exception as send_exc:  # noqa: BLE001
                        print(
                            f"mneme_worker: failed sending CANCELLED: {send_exc}",
                            file=sys.stderr,
                        )
                    continue

                handler = self._handlers.get(ctx.effect_id)
                if handler is None:
                    try:
                        self._send(
                            {
                                "msg_type": "Failed",
                                "attempt_id": ctx.attempt_id,
                                "instance_id": ctx.instance_id,
                                "emitter_epoch": ctx.fencing_epoch,
                                "error": val_str(
                                    f"UNREGISTERED_EFFECT:{ctx.effect_id}"
                                ),
                            }
                        )
                    except Exception as send_exc:  # noqa: BLE001
                        print(
                            f"mneme_worker: failed sending UNREGISTERED_EFFECT: {send_exc}",
                            file=sys.stderr,
                        )
                    continue

                try:
                    raw_result = handler(ctx)
                except WorkerFailedError as exc:
                    try:
                        err_val = validate_val(exc.error_val)
                        self._send(
                            {
                                "msg_type": "Failed",
                                "attempt_id": ctx.attempt_id,
                                "instance_id": ctx.instance_id,
                                "emitter_epoch": ctx.fencing_epoch,
                                "error": err_val,
                            }
                        )
                    except Exception as send_exc:  # noqa: BLE001
                        self._send_bounded_unknown(
                            ctx.attempt_id,
                            ctx.instance_id,
                            ctx.fencing_epoch,
                            f"FAILED_ENVELOPE_SEND_ERROR:{_safe_exc_text(send_exc)}",
                        )
                    continue
                except WorkerUnknownError as exc:
                    try:
                        raw_reason = exc.reason
                        reason_text = (
                            raw_reason
                            if isinstance(raw_reason, str)
                            else str(raw_reason)
                        )
                    except Exception as attr_exc:  # noqa: BLE001
                        reason_text = (
                            f"UNKNOWN_ERROR_NO_REASON:{_safe_exc_text(attr_exc)}"
                        )
                    self._send_bounded_unknown(
                        ctx.attempt_id,
                        ctx.instance_id,
                        ctx.fencing_epoch,
                        _truncate_utf8(reason_text, _MAX_FALLBACK_REASON_BYTES),
                    )
                    continue
                except Exception as exc:  # noqa: BLE001
                    # P0-01: Unexpected exceptions after possible side effects MUST emit Unknown, NEVER Failed!
                    self._send_bounded_unknown(
                        ctx.attempt_id,
                        ctx.instance_id,
                        ctx.fencing_epoch,
                        _safe_exc_text(exc),
                    )
                    continue

                # Validate & serialize response separately from handler execution (P0-01!)
                try:
                    if isinstance(raw_result, CompletedResult):
                        output_val = validate_val(raw_result.output)
                        resp_blobs = [
                            _validate_blob_ref(b, "Completed.blob_refs[]")
                            for b in raw_result.blob_refs
                        ]
                    else:
                        output_val = validate_val(raw_result)
                        resp_blobs = []
                    self._send(
                        {
                            "msg_type": "Completed",
                            "attempt_id": ctx.attempt_id,
                            "instance_id": ctx.instance_id,
                            "emitter_epoch": ctx.fencing_epoch,
                            "output": output_val,
                            "blob_refs": resp_blobs,
                        }
                    )
                except Exception as enc_exc:  # noqa: BLE001
                    # External side effect may already have committed -> emit bounded Unknown!
                    self._send_bounded_unknown(
                        ctx.attempt_id,
                        ctx.instance_id,
                        ctx.fencing_epoch,
                        f"RESPONSE_ENCODE_ERROR:{_safe_exc_text(enc_exc)}",
                    )
            finally:
                with self._lock:
                    self._active_cancel_events.pop(key, None)


def _parse_committed_items(argv: list[str]) -> set[str]:
    items: set[str] = set()
    for i, arg in enumerate(argv):
        if arg == "--committed-items" and i + 1 < len(argv):
            items.update(k.strip() for k in argv[i + 1].split(",") if k.strip())
        elif arg.startswith("--committed-items="):
            raw = arg.split("=", 1)[1]
            items.update(k.strip() for k in raw.split(",") if k.strip())
    return items


def _run_example_billing(honest: bool = True) -> None:
    """Built-in runnable billing worker for live Rust subprocess, migration & conformance tests."""
    worker = MnemeWorker()
    counter = {"charges": 0, "refunds": 0}
    committed_items = _parse_committed_items(sys.argv[1:])

    @worker.effect("billing.charge")
    def handle_charge(ctx: InvokeContext) -> Any:
        ctx.emit_event(
            val_str("charging_in_python"),
            stream_id="progress",
            decision_bearing=False,
            is_final=False,
        )
        ctx.emit_event(
            val_record({"stage": val_str("authorized"), "lang": val_str("python")}),
            stream_id="progress",
            decision_bearing=True,
            is_final=True,
        )

        def do_charge() -> Any:
            counter["charges"] += 1
            committed_items.add(ctx.op_id["business_key"])
            return val_record(
                {
                    "charged": val_bool(True),
                    "lang": val_str("python"),
                    "charge_seq": val_int(counter["charges"]),
                    "dedup_key": val_str(ctx.dedup_key or ""),
                }
            )

        if honest:
            return worker.idempotent_get_or_run(ctx, do_charge)
        return do_charge()

    @worker.effect("billing.query_charge")
    def handle_query_charge(ctx: InvokeContext) -> Any:
        key = ctx.op_id["business_key"]
        if isinstance(ctx.input, dict) and "Record" in ctx.input:
            rec = ctx.input["Record"]
            if isinstance(rec, dict):
                item_v = rec.get("item_key") or rec.get("order_id")
                if isinstance(item_v, dict) and isinstance(item_v.get("Str"), str):
                    key = item_v["Str"]
        return val_record(
            {
                "committed": val_bool(key in committed_items),
                "item_key": val_str(key),
                "lang": val_str("python"),
            }
        )

    @worker.effect("billing.refund")
    def handle_refund(ctx: InvokeContext) -> Any:
        def do_refund() -> Any:
            counter["refunds"] += 1
            return val_record(
                {
                    "refunded": val_bool(True),
                    "lang": val_str("python"),
                    "refund_seq": val_int(counter["refunds"]),
                    "dedup_key": val_str(ctx.dedup_key or ""),
                }
            )

        if honest:
            return worker.idempotent_get_or_run(ctx, do_refund)
        return do_refund()

    worker.serve_forever()


if __name__ == "__main__":
    if "--example-billing" in sys.argv:
        _run_example_billing(honest=True)
    elif "--example-billing-lying" in sys.argv:
        _run_example_billing(honest=False)
    else:
        print(
            "Usage: python mneme_worker.py [--example-billing | --example-billing-lying]",
            file=sys.stderr,
        )
        sys.exit(2)
