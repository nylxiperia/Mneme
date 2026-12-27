/**
 * Mneme Polyglot Worker SDK for TypeScript / JavaScript
 * Zero npm dependencies; runs natively on Bun (`bun run mneme_worker.ts`) and
 * Node 22.18+ (`node mneme_worker.ts`, default type-stripping).
 *
 * Wire protocol: strict UTF-8 NDJSON on stdin/stdout with lossless 64-bit integer
 * parsing/serialization (`bigint`) and O(1)-memory frame capping; diagnostics go to stderr.
 */

import * as fs from "node:fs";
import * as path from "node:path";

export const MAX_NDJSON_LINE_BYTES = 1024 * 1024;
export const I64_MIN = -(1n << 63n);
export const I64_MAX = (1n << 63n) - 1n;
export const U32_MAX = (1n << 32n) - 1n;
export const U64_MAX = (1n << 64n) - 1n;
const MAX_FALLBACK_REASON_BYTES = 512;

/** Distinct wrapper for fractional/exponent JSON numbers so `1.00000000000000001` NEVER rounds into an integer (P0-02!). */
export class JsonFloat {
	readonly raw: string;
	constructor(raw: string) {
		this.raw = raw;
	}
}

// ---------------------------------------------------------------------------
// Zero-dependency standard BLAKE3 (256-bit) for cryptographic blob integrity (P1-11)
// ---------------------------------------------------------------------------

const B3_IV = new Uint32Array([
	0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c,
	0x1f83d9ab, 0x5be0cd19,
]);
const B3_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const B3_CHUNK_START = 1;
const B3_CHUNK_END = 2;
const B3_PARENT = 4;
const B3_ROOT = 8;

function b3Rotr32(x: number, n: number): number {
	return ((x >>> n) | (x << (32 - n))) >>> 0;
}

function b3G(
	st: Uint32Array,
	a: number,
	b: number,
	c: number,
	d: number,
	mx: number,
	my: number,
): void {
	st[a] = (st[a] + st[b] + mx) >>> 0;
	st[d] = b3Rotr32(st[d] ^ st[a], 16);
	st[c] = (st[c] + st[d]) >>> 0;
	st[b] = b3Rotr32(st[b] ^ st[c], 12);
	st[a] = (st[a] + st[b] + my) >>> 0;
	st[d] = b3Rotr32(st[d] ^ st[a], 8);
	st[c] = (st[c] + st[d]) >>> 0;
	st[b] = b3Rotr32(st[b] ^ st[c], 7);
}

function b3Compress(
	cv: Uint32Array,
	blockWords: Uint32Array,
	counter: bigint,
	blockLen: number,
	flags: number,
): Uint32Array {
	const st = new Uint32Array(16);
	st.set(cv, 0);
	st[8] = B3_IV[0];
	st[9] = B3_IV[1];
	st[10] = B3_IV[2];
	st[11] = B3_IV[3];
	st[12] = Number(counter & 0xffffffffn) >>> 0;
	st[13] = Number((counter >> 32n) & 0xffffffffn) >>> 0;
	st[14] = blockLen >>> 0;
	st[15] = flags >>> 0;
	let m = new Uint32Array(blockWords);
	for (let r = 0; r < 7; r++) {
		b3G(st, 0, 4, 8, 12, m[0], m[1]);
		b3G(st, 1, 5, 9, 13, m[2], m[3]);
		b3G(st, 2, 6, 10, 14, m[4], m[5]);
		b3G(st, 3, 7, 11, 15, m[6], m[7]);
		b3G(st, 0, 5, 10, 15, m[8], m[9]);
		b3G(st, 1, 6, 11, 12, m[10], m[11]);
		b3G(st, 2, 7, 8, 13, m[12], m[13]);
		b3G(st, 3, 4, 9, 14, m[14], m[15]);
		if (r < 6) {
			const next = new Uint32Array(16);
			for (let i = 0; i < 16; i++) next[i] = m[B3_PERM[i]];
			m = next;
		}
	}
	for (let i = 0; i < 8; i++) {
		st[i] = (st[i] ^ st[i + 8]) >>> 0;
		st[i + 8] = (st[i + 8] ^ cv[i]) >>> 0;
	}
	return st;
}

function b3ReadBlockWords(
	bytes: Uint8Array,
	start: number,
	len: number,
): Uint32Array {
	const words = new Uint32Array(16);
	for (let i = 0; i < len; i++) {
		words[i >>> 2] |= bytes[start + i] << ((i & 3) * 8);
	}
	return words;
}

function b3WordsToHex(words: Uint32Array): string {
	let out = "";
	for (let i = 0; i < 8; i++) {
		const w = words[i];
		for (let b = 0; b < 4; b++) {
			out += ((w >>> (b * 8)) & 0xff).toString(16).padStart(2, "0");
		}
	}
	return out;
}

function b3ParentBlock(left: Uint32Array, right: Uint32Array): Uint32Array {
	const blk = new Uint32Array(16);
	blk.set(left, 0);
	blk.set(right, 8);
	return blk;
}

export function blake3Hex(data: Uint8Array): string {
	const n = data.byteLength;
	if (n <= 1024) {
		let cv: Uint32Array = new Uint32Array(B3_IV);
		let pos = 0;
		let bidx = 0;
		while (true) {
			const blen = Math.min(64, n - pos);
			const words = b3ReadBlockWords(data, pos, blen);
			const isFirst = bidx === 0;
			const isLast = pos + 64 >= n;
			const flags =
				(isFirst ? B3_CHUNK_START : 0) | (isLast ? B3_CHUNK_END | B3_ROOT : 0);
			const out = b3Compress(cv, words, 0n, blen, flags);
			if (isLast) return b3WordsToHex(out);
			cv = out.subarray(0, 8);
			pos += 64;
			bidx++;
		}
	}

	const cvStack: Uint32Array[] = [];
	let chunkCounter = 0n;
	let offset = 0;
	while (offset < n) {
		const chunkEnd = Math.min(n, offset + 1024);
		const isLastChunk = chunkEnd >= n;
		let cv: Uint32Array = new Uint32Array(B3_IV);
		let cpos = offset;
		let bidx = 0;
		while (true) {
			const blen = Math.min(64, chunkEnd - cpos);
			const words = b3ReadBlockWords(data, cpos, blen);
			const isFirst = bidx === 0;
			const isLastBlk = cpos + 64 >= chunkEnd;
			const flags =
				(isFirst ? B3_CHUNK_START : 0) | (isLastBlk ? B3_CHUNK_END : 0);
			const out = b3Compress(cv, words, chunkCounter, blen, flags);
			cv = out.subarray(0, 8);
			if (isLastBlk) break;
			cpos += 64;
			bidx++;
		}
		offset = chunkEnd;
		chunkCounter += 1n;
		if (!isLastChunk) {
			let total = chunkCounter;
			while ((total & 1n) === 0n) {
				const left = cvStack.pop();
				if (!left) throw new Error("blake3 cvStack underflow");
				cv = b3Compress(
					B3_IV,
					b3ParentBlock(left, cv),
					0n,
					64,
					B3_PARENT,
				).subarray(0, 8);
				total >>= 1n;
			}
			cvStack.push(cv);
		} else {
			while (cvStack.length > 1) {
				const left = cvStack.pop();
				if (!left) throw new Error("blake3 cvStack underflow");
				cv = b3Compress(
					B3_IV,
					b3ParentBlock(left, cv),
					0n,
					64,
					B3_PARENT,
				).subarray(0, 8);
			}
			const left = cvStack.pop();
			if (!left) throw new Error("blake3 cvStack underflow");
			const root = b3Compress(
				B3_IV,
				b3ParentBlock(left, cv),
				0n,
				64,
				B3_PARENT | B3_ROOT,
			);
			return b3WordsToHex(root);
		}
	}
	throw new Error("unreachable");
}

export type WireInt = bigint;

export interface OperationId {
	instance_id: string;
	namespace: string;
	business_key: string;
}

export interface BlobRef {
	blake3: string;
	len_bytes: WireInt;
	encoding: string;
	retention_ms: WireInt;
}

export type MnemeOutcome =
	{ Committed: MnemeVal } | { Failed: MnemeVal } | { Unknown: OperationId };

export type MnemeVal =
	| "Unit"
	| { Bool: boolean }
	| { Int: WireInt }
	| { Str: string }
	| { List: MnemeVal[] }
	| { Record: Record<string, MnemeVal> }
	| { Variant: { tag: string; payload: MnemeVal } }
	| { ResultOk: MnemeVal }
	| { ResultErr: MnemeVal }
	| { OpRef: OperationId }
	| { Outcome: MnemeOutcome };

export type WorkerMessage =
	| {
			msg_type: "Invoke";
			attempt_id: string;
			instance_id: string;
			op_id: OperationId;
			effect_id: string;
			contract_ver: WireInt;
			fencing_epoch: WireInt;
			dedup_key?: string | null;
			deadline_ms: WireInt;
			input: MnemeVal;
			blob_refs?: BlobRef[];
	  }
	| {
			msg_type: "Completed";
			attempt_id: string;
			instance_id: string;
			emitter_epoch: WireInt;
			output: MnemeVal;
			blob_refs: BlobRef[];
	  }
	| {
			msg_type: "Failed";
			attempt_id: string;
			instance_id: string;
			emitter_epoch: WireInt;
			error: MnemeVal;
	  }
	| {
			msg_type: "Unknown";
			attempt_id: string;
			instance_id: string;
			emitter_epoch: WireInt;
			reason: string;
	  }
	| {
			msg_type: "CancelRequested";
			attempt_id: string;
			instance_id: string;
			emitter_epoch: WireInt;
	  }
	| {
			msg_type: "Event";
			correlation_id: string;
			instance_id: string;
			emitter_epoch: WireInt;
			stream_id: string | null;
			chunk_seq: WireInt;
			decision_bearing: boolean;
			is_final: boolean;
			truncated: boolean;
			payload: MnemeVal;
	  };

// ---------------------------------------------------------------------------
// Lossless RFC 8259 JSON parser & serializer (preserves full i64 & u64 as bigint)
// ---------------------------------------------------------------------------

export function parseLosslessJson(text: string): unknown {
	let pos = 0;
	const len = text.length;

	const skipWs = (): void => {
		while (pos < len) {
			const c = text.charCodeAt(pos);
			if (c === 32 || c === 9 || c === 10 || c === 13) pos++;
			else break;
		}
	};

	const parseString = (): string => {
		const start = pos;
		pos++; // opening quote
		while (pos < len) {
			const c = text.charCodeAt(pos);
			if (c === 34) {
				pos++;
				return JSON.parse(text.slice(start, pos)) as string;
			}
			if (c === 92) {
				pos += 2;
				continue;
			}
			if (c < 0x20) {
				throw new SyntaxError(`unescaped control char at ${pos}`);
			}
			pos++;
		}
		throw new SyntaxError("unterminated string");
	};

	const parseNumber = (): bigint | JsonFloat => {
		const start = pos;
		let isFloat = false;
		if (text.charCodeAt(pos) === 45) pos++; // '-'
		if (pos >= len) throw new SyntaxError("invalid number");
		if (text.charCodeAt(pos) === 48) {
			pos++;
		} else if (text.charCodeAt(pos) >= 49 && text.charCodeAt(pos) <= 57) {
			while (
				pos < len &&
				text.charCodeAt(pos) >= 48 &&
				text.charCodeAt(pos) <= 57
			)
				pos++;
		} else {
			throw new SyntaxError(`invalid number at ${pos}`);
		}
		if (pos < len && text.charCodeAt(pos) === 46) {
			isFloat = true;
			pos++;
			if (
				pos >= len ||
				text.charCodeAt(pos) < 48 ||
				text.charCodeAt(pos) > 57
			) {
				throw new SyntaxError(`invalid fraction at ${pos}`);
			}
			while (
				pos < len &&
				text.charCodeAt(pos) >= 48 &&
				text.charCodeAt(pos) <= 57
			)
				pos++;
		}
		if (
			pos < len &&
			(text.charCodeAt(pos) === 101 || text.charCodeAt(pos) === 69)
		) {
			isFloat = true;
			pos++;
			if (
				pos < len &&
				(text.charCodeAt(pos) === 43 || text.charCodeAt(pos) === 45)
			)
				pos++;
			if (
				pos >= len ||
				text.charCodeAt(pos) < 48 ||
				text.charCodeAt(pos) > 57
			) {
				throw new SyntaxError(`invalid exponent at ${pos}`);
			}
			while (
				pos < len &&
				text.charCodeAt(pos) >= 48 &&
				text.charCodeAt(pos) <= 57
			)
				pos++;
		}
		const token = text.slice(start, pos);
		return isFloat ? new JsonFloat(token) : BigInt(token);
	};

	const parseValue = (depth: number): unknown => {
		if (depth > 128) throw new SyntaxError("JSON nesting depth exceeds 128");
		skipWs();
		if (pos >= len) throw new SyntaxError("unexpected end of JSON");
		const c = text.charCodeAt(pos);
		if (c === 34) return parseString();
		if (c === 123) {
			pos++;
			const obj: Record<string, unknown> = Object.create(null) as Record<
				string,
				unknown
			>;
			skipWs();
			if (pos < len && text.charCodeAt(pos) === 125) {
				pos++;
				return obj;
			}
			while (true) {
				skipWs();
				if (pos >= len || text.charCodeAt(pos) !== 34) {
					throw new SyntaxError(`expected object key at ${pos}`);
				}
				const key = parseString();
				skipWs();
				if (pos >= len || text.charCodeAt(pos) !== 58) {
					throw new SyntaxError(`expected ':' at ${pos}`);
				}
				pos++;
				Object.defineProperty(obj, key, {
					value: parseValue(depth + 1),
					enumerable: true,
					writable: true,
					configurable: true,
				});
				skipWs();
				if (pos < len && text.charCodeAt(pos) === 44) {
					pos++;
					continue;
				}
				if (pos < len && text.charCodeAt(pos) === 125) {
					pos++;
					return obj;
				}
				throw new SyntaxError(`expected ',' or '}' at ${pos}`);
			}
		}
		if (c === 91) {
			pos++;
			const arr: unknown[] = [];
			skipWs();
			if (pos < len && text.charCodeAt(pos) === 93) {
				pos++;
				return arr;
			}
			while (true) {
				arr.push(parseValue(depth + 1));
				skipWs();
				if (pos < len && text.charCodeAt(pos) === 44) {
					pos++;
					continue;
				}
				if (pos < len && text.charCodeAt(pos) === 93) {
					pos++;
					return arr;
				}
				throw new SyntaxError(`expected ',' or ']' at ${pos}`);
			}
		}
		if (c === 116 && text.startsWith("true", pos)) {
			pos += 4;
			return true;
		}
		if (c === 102 && text.startsWith("false", pos)) {
			pos += 5;
			return false;
		}
		if (c === 110 && text.startsWith("null", pos)) {
			pos += 4;
			return null;
		}
		if (c === 45 || (c >= 48 && c <= 57)) {
			return parseNumber();
		}
		throw new SyntaxError(`unexpected token at ${pos}`);
	};

	const result = parseValue(0);
	skipWs();
	if (pos !== len) throw new SyntaxError(`trailing characters at ${pos}`);
	return result;
}

function hasLoneSurrogate(s: string): boolean {
	for (let i = 0; i < s.length; i++) {
		const code = s.charCodeAt(i);
		if (code >= 0xd800 && code <= 0xdbff) {
			if (i + 1 >= s.length) return true;
			const next = s.charCodeAt(i + 1);
			if (next < 0xdc00 || next > 0xdfff) return true;
			i++;
		} else if (code >= 0xdc00 && code <= 0xdfff) {
			return true;
		}
	}
	return false;
}

export function stringifyLosslessJson(val: unknown, depth = 0): string {
	if (depth > 128) throw new RangeError("JSON serialization depth exceeds 128");
	if (val === null) return "null";
	if (typeof val === "boolean") return val ? "true" : "false";
	if (typeof val === "bigint") return val.toString(10);
	if (val instanceof JsonFloat) return val.raw;
	if (typeof val === "number") {
		if (!Number.isFinite(val)) {
			throw new RangeError(`non-finite number cannot be serialized: ${val}`);
		}
		return String(val);
	}
	if (typeof val === "string") {
		if (hasLoneSurrogate(val)) {
			throw new RangeError(
				"string contains lone UTF-16 surrogate (invalid UTF-8 JSON)",
			);
		}
		return JSON.stringify(val);
	}
	if (Array.isArray(val)) {
		const parts: string[] = [];
		for (let i = 0; i < val.length; i++) {
			parts.push(stringifyLosslessJson(val[i], depth + 1));
		}
		return `[${parts.join(",")}]`;
	}
	if (typeof val === "object") {
		const rec = val as Record<string, unknown>;
		const keys = Object.keys(rec);
		const parts: string[] = [];
		for (const k of keys) {
			if (hasLoneSurrogate(k)) {
				throw new RangeError(
					"object key contains lone UTF-16 surrogate (invalid UTF-8 JSON)",
				);
			}
			const v = rec[k];
			if (v === undefined) continue;
			parts.push(`${JSON.stringify(k)}:${stringifyLosslessJson(v, depth + 1)}`);
		}
		return `{${parts.join(",")}}`;
	}
	throw new TypeError(`unsupported JSON value type: ${typeof val}`);
}

// ---------------------------------------------------------------------------
// Strict Runtime Validation & MnemeVal Constructors
// ---------------------------------------------------------------------------

function toExactBigInt(n: number | bigint, ctx: string): bigint {
	if (typeof n === "bigint") return n;
	if (typeof n === "number") {
		if (
			!Number.isFinite(n) ||
			!Number.isInteger(n) ||
			!Number.isSafeInteger(n)
		) {
			throw new RangeError(
				`${ctx} requires safe integer or bigint (got ${String(n)})`,
			);
		}
		return BigInt(n);
	}
	throw new TypeError(`${ctx} requires integer or bigint (got ${typeof n})`);
}

function requireI64(n: unknown, ctx: string): bigint {
	const v = toExactBigInt(n as number | bigint, ctx);
	if (v < I64_MIN || v > I64_MAX) {
		throw new RangeError(`${ctx} out of i64 range: ${v.toString()}`);
	}
	return v;
}

function requireU64(n: unknown, ctx: string): bigint {
	const v = toExactBigInt(n as number | bigint, ctx);
	if (v < 0n || v > U64_MAX) {
		throw new RangeError(`${ctx} out of u64 range: ${v.toString()}`);
	}
	return v;
}

function requireU32(n: unknown, ctx: string): bigint {
	const v = toExactBigInt(n as number | bigint, ctx);
	if (v < 0n || v > U32_MAX) {
		throw new RangeError(`${ctx} out of u32 range: ${v.toString()}`);
	}
	return v;
}

function requireStr(s: unknown, ctx: string): string {
	if (typeof s !== "string") throw new TypeError(`${ctx} requires string`);
	if (hasLoneSurrogate(s)) {
		throw new RangeError(
			`${ctx} contains lone UTF-16 surrogate (invalid UTF-8 JSON)`,
		);
	}
	return s;
}

function requireBool(b: unknown, ctx: string): boolean {
	if (typeof b !== "boolean") throw new TypeError(`${ctx} requires boolean`);
	return b;
}

function isPlainRecord(x: unknown): x is Record<string, unknown> {
	return typeof x === "object" && x !== null && !Array.isArray(x);
}

function validateOpId(x: unknown, ctx: string): OperationId {
	if (!isPlainRecord(x)) throw new TypeError(`${ctx} must be object`);
	return {
		instance_id: requireStr(x.instance_id, `${ctx}.instance_id`),
		namespace: requireStr(x.namespace, `${ctx}.namespace`),
		business_key: requireStr(x.business_key, `${ctx}.business_key`),
	};
}

function validateBlobRef(x: unknown, ctx: string): BlobRef {
	if (!isPlainRecord(x)) throw new TypeError(`${ctx} must be object`);
	const h = requireStr(x.blake3, `${ctx}.blake3`);
	if (!/^[0-9a-f]{64}$/.test(h)) {
		throw new RangeError(`${ctx}.blake3 must be 64-char lowercase hex`);
	}
	return {
		blake3: h,
		len_bytes: requireU64(x.len_bytes, `${ctx}.len_bytes`),
		encoding: requireStr(x.encoding, `${ctx}.encoding`),
		retention_ms: requireU64(x.retention_ms, `${ctx}.retention_ms`),
	};
}

export function validateVal(val: unknown, depth = 0): MnemeVal {
	if (depth > 64) throw new RangeError("MnemeVal nesting depth exceeds 64");
	if (val === "Unit") return "Unit";
	if (!isPlainRecord(val)) throw new TypeError("invalid MnemeVal");
	const keys = Object.keys(val);
	if (keys.length !== 1)
		throw new TypeError("MnemeVal must be single-key object");
	const tag = keys[0];
	const inner = val[tag];
	switch (tag) {
		case "Bool":
			return { Bool: requireBool(inner, "Val::Bool") };
		case "Int":
			return { Int: requireI64(inner, "Val::Int") };
		case "Str":
			return { Str: requireStr(inner, "Val::Str") };
		case "List": {
			if (!Array.isArray(inner)) throw new TypeError("Val::List must be array");
			return { List: inner.map((x) => validateVal(x, depth + 1)) };
		}
		case "Record": {
			if (!isPlainRecord(inner))
				throw new TypeError("Val::Record must be object");
			const out: Record<string, MnemeVal> = Object.create(null) as Record<
				string,
				MnemeVal
			>;
			for (const k of Object.keys(inner)) {
				Object.defineProperty(out, k, {
					value: validateVal(inner[k], depth + 1),
					enumerable: true,
					writable: true,
					configurable: true,
				});
			}
			return { Record: out };
		}
		case "ResultOk":
			return { ResultOk: validateVal(inner, depth + 1) };
		case "ResultErr":
			return { ResultErr: validateVal(inner, depth + 1) };
		case "Variant": {
			if (!isPlainRecord(inner))
				throw new TypeError("Val::Variant must be object");
			return {
				Variant: {
					tag: requireStr(inner.tag, "Val::Variant.tag"),
					payload: validateVal(inner.payload, depth + 1),
				},
			};
		}
		case "OpRef":
			return { OpRef: validateOpId(inner, "Val::OpRef") };
		case "Outcome": {
			if (!isPlainRecord(inner))
				throw new TypeError("Val::Outcome must be object");
			const okeys = Object.keys(inner);
			if (okeys.length !== 1)
				throw new TypeError("Val::Outcome must be single-key object");
			const otag = okeys[0];
			if (otag === "Committed") {
				return {
					Outcome: { Committed: validateVal(inner.Committed, depth + 1) },
				};
			}
			if (otag === "Failed") {
				return { Outcome: { Failed: validateVal(inner.Failed, depth + 1) } };
			}
			if (otag === "Unknown") {
				return {
					Outcome: { Unknown: validateOpId(inner.Unknown, "Outcome::Unknown") },
				};
			}
			throw new TypeError(`unknown Outcome tag: ${otag}`);
		}
		default:
			throw new TypeError(`unknown MnemeVal tag: ${tag}`);
	}
}

export const valUnit = (): MnemeVal => "Unit";
export const valBool = (b: boolean): MnemeVal => ({
	Bool: requireBool(b, "valBool"),
});
export const valInt = (n: number | bigint): MnemeVal => ({
	Int: requireI64(n, "valInt"),
});
export const valStr = (s: string): MnemeVal => ({
	Str: requireStr(s, "valStr"),
});
export const valList = (items: MnemeVal[]): MnemeVal => ({
	List: items.map((x) => validateVal(x)),
});
export const valRecord = (fields: Record<string, MnemeVal>): MnemeVal => {
	const out: Record<string, MnemeVal> = Object.create(null) as Record<
		string,
		MnemeVal
	>;
	for (const k of Object.keys(fields)) {
		Object.defineProperty(out, k, {
			value: validateVal(fields[k]),
			enumerable: true,
			writable: true,
			configurable: true,
		});
	}
	return { Record: out };
};
export const valOk = (inner: MnemeVal): MnemeVal => ({
	ResultOk: validateVal(inner),
});
export const valErr = (inner: MnemeVal): MnemeVal => ({
	ResultErr: validateVal(inner),
});
export const valVariant = (tag: string, payload: MnemeVal): MnemeVal => ({
	Variant: {
		tag: requireStr(tag, "valVariant.tag"),
		payload: validateVal(payload),
	},
});
export const valOpRef = (opId: OperationId): MnemeVal => ({
	OpRef: validateOpId(opId, "valOpRef"),
});
export const valOutcomeCommitted = (inner: MnemeVal): MnemeVal => ({
	Outcome: { Committed: validateVal(inner) },
});
export const valOutcomeFailed = (inner: MnemeVal): MnemeVal => ({
	Outcome: { Failed: validateVal(inner) },
});
export const valOutcomeUnknown = (opId: OperationId): MnemeVal => ({
	Outcome: { Unknown: validateOpId(opId, "valOutcomeUnknown") },
});

export interface CompletedResult {
	readonly $mnemeCompleted: true;
	readonly output: MnemeVal;
	readonly blobRefs: BlobRef[];
}

export function completedResult(
	output: MnemeVal,
	blobRefs: BlobRef[] = [],
): CompletedResult {
	return {
		$mnemeCompleted: true,
		output: validateVal(output),
		blobRefs: blobRefs.map((b) =>
			validateBlobRef(b, "completedResult.blobRefs[]"),
		),
	};
}

function isCompletedResult(x: unknown): x is CompletedResult {
	return isPlainRecord(x) && x.$mnemeCompleted === true;
}

export class WorkerFailedError extends Error {
	readonly errorVal: MnemeVal;
	constructor(errorVal: MnemeVal) {
		const checked = validateVal(errorVal);
		super(stringifyLosslessJson(checked));
		this.errorVal = checked;
	}
}

export class WorkerUnknownError extends Error {
	readonly reason: string;
	constructor(reason: string) {
		super(reason);
		this.reason = String(reason);
	}
}

export interface EmitEventOptions {
	streamId?: string | null;
	chunkSeq?: number | bigint;
	decisionBearing?: boolean;
	isFinal?: boolean;
	truncated?: boolean;
}

export class InvokeContext {
	readonly attemptId: string;
	readonly instanceId: string;
	readonly opId: OperationId;
	readonly effectId: string;
	readonly contractVer: WireInt;
	readonly fencingEpoch: WireInt;
	readonly dedupKey: string | null;
	readonly deadlineMs: WireInt;
	readonly inputVal: MnemeVal;
	readonly blobRefs: BlobRef[];
	private readonly sendFn: (msg: WorkerMessage) => void;
	private cancelled = false;
	private readonly streamLastSeq = new Map<string, bigint>();
	private readonly streamFinalized = new Set<string>();

	constructor(
		msg: {
			attempt_id: string;
			instance_id: string;
			op_id: OperationId;
			effect_id: string;
			contract_ver: WireInt;
			fencing_epoch: WireInt;
			dedup_key: string | null;
			deadline_ms: WireInt;
			input: MnemeVal;
			blob_refs: BlobRef[];
		},
		sendFn: (msg: WorkerMessage) => void,
	) {
		this.attemptId = msg.attempt_id;
		this.instanceId = msg.instance_id;
		this.opId = msg.op_id;
		this.effectId = msg.effect_id;
		this.contractVer = msg.contract_ver;
		this.fencingEpoch = msg.fencing_epoch;
		this.dedupKey = msg.dedup_key;
		this.deadlineMs = msg.deadline_ms;
		this.inputVal = msg.input;
		this.blobRefs = msg.blob_refs;
		this.sendFn = sendFn;
	}

	/** Internal hook called immediately by stdin reader when `CancelRequested` arrives. */
	markCancelled(): void {
		this.cancelled = true;
	}

	isCancelled(): boolean {
		return this.cancelled;
	}

	readBlob(blobDir: string, bref: BlobRef): Uint8Array {
		const checked = validateBlobRef(bref, "readBlob");
		const dirStat = fs.lstatSync(blobDir);
		if (dirStat.isSymbolicLink() || !dirStat.isDirectory()) {
			throw new Error(`blobDir must be a real directory: ${blobDir}`);
		}
		const target = path.join(blobDir, `${checked.blake3}.blob`);
		const st = fs.lstatSync(target);
		if (st.isSymbolicLink() || !st.isFile()) {
			throw new Error(`blob missing or symlink rejected: ${checked.blake3}`);
		}
		const bytes = fs.readFileSync(target);
		if (BigInt(bytes.byteLength) !== checked.len_bytes) {
			throw new Error(
				`blob len_bytes mismatch for ${checked.blake3}: expected ${checked.len_bytes.toString()}, got ${bytes.byteLength}`,
			);
		}
		const actualHash = blake3Hex(bytes);
		if (actualHash !== checked.blake3) {
			throw new Error(
				`blob BLAKE3 integrity mismatch: expected ${checked.blake3}, got ${actualHash}`,
			);
		}
		return bytes;
	}

	emitEvent(payload: MnemeVal, opts: EmitEventOptions = {}): void {
		const streamId = opts.streamId === undefined ? "stdout" : opts.streamId;
		if (streamId !== null && typeof streamId !== "string") {
			throw new TypeError("streamId must be string or null");
		}
		const sid = streamId ?? "default";
		if (this.streamFinalized.has(sid)) {
			throw new Error(`stream '${sid}' is already finalized`);
		}
		let seq: bigint;
		if (opts.chunkSeq === undefined) {
			const prev = this.streamLastSeq.get(sid);
			if (prev !== undefined && prev >= U64_MAX) {
				throw new RangeError(
					`STREAM_SEQ_OVERFLOW on '${sid}': cannot exceed u64::MAX`,
				);
			}
			seq = prev === undefined ? 0n : prev + 1n;
		} else {
			seq = requireU64(opts.chunkSeq, "emitEvent.chunkSeq");
			const prev = this.streamLastSeq.get(sid);
			if (prev !== undefined && seq <= prev) {
				throw new Error(
					`STREAM_NON_MONOTONIC_SEQ on '${sid}': last=${prev.toString()}, got=${seq.toString()}`,
				);
			}
		}
		const validatedPayload = validateVal(payload);
		const isFinal = opts.isFinal ?? false;
		this.sendFn({
			msg_type: "Event",
			correlation_id: this.attemptId,
			instance_id: this.instanceId,
			emitter_epoch: this.fencingEpoch,
			stream_id: streamId,
			chunk_seq: seq,
			decision_bearing: opts.decisionBearing ?? false,
			is_final: isFinal,
			truncated: opts.truncated ?? false,
			payload: validatedPayload,
		});
		this.streamLastSeq.set(sid, seq);
		if (isFinal) {
			this.streamFinalized.add(sid);
		}
	}
}

export type HandlerReturn = MnemeVal | CompletedResult;
export type EffectHandler = (
	ctx: InvokeContext,
) => HandlerReturn | Promise<HandlerReturn>;

function safeErrorString(err: unknown): string {
	try {
		if (err instanceof Error) {
			return `${err.name}: ${err.message}`;
		}
	} catch {
		// `instanceof` or getter threw (e.g. revoked Proxy) -> fall through safely.
	}
	try {
		return String(err);
	} catch {
		try {
			return Object.prototype.toString.call(err);
		} catch {
			return "<unprintable exception>";
		}
	}
}

function truncateUtf8(text: string, maxBytes: number): string {
	// Buffer.from(..., "utf8") replaces lone UTF-16 surrogates with U+FFFD so output is always valid UTF-8.
	const buf = Buffer.from(text, "utf8");
	if (buf.byteLength <= maxBytes) return buf.toString("utf8");
	let end = maxBytes;
	while (end > 0 && (buf[end] & 0xc0) === 0x80) end--;
	return buf.subarray(0, end).toString("utf8");
}

function cancelRegistryKey(
	instanceId: string,
	attemptId: string,
	epoch: bigint,
): string {
	return JSON.stringify([instanceId, attemptId, epoch.toString(10)]);
}

export class MnemeWorker {
	private readonly handlers = new Map<string, EffectHandler>();
	private readonly pendingCancels = new Set<string>();
	private readonly activeContexts = new Map<string, InvokeContext>();
	// Injective nested Map (`effectId -> dedupKey -> in-flight/resolved Promise`) prevents
	// BOTH delimiter collisions AND duplicate concurrent executions (P0-04!).
	private readonly dedupCache = new Map<
		string,
		Map<string, Promise<MnemeVal>>
	>();

	register(effectId: string, handler: EffectHandler): this {
		this.handlers.set(effectId, handler);
		return this;
	}

	async idempotentGetOrRun(
		ctx: InvokeContext,
		fn: () => MnemeVal | Promise<MnemeVal>,
	): Promise<MnemeVal> {
		if (ctx.dedupKey === null) {
			return await fn();
		}
		let perEffect = this.dedupCache.get(ctx.effectId);
		if (!perEffect) {
			perEffect = new Map<string, Promise<MnemeVal>>();
			this.dedupCache.set(ctx.effectId, perEffect);
		}
		const existing = perEffect.get(ctx.dedupKey);
		if (existing !== undefined) {
			return await existing;
		}
		const key = ctx.dedupKey;
		const effectMap = perEffect;
		const p = Promise.resolve()
			.then(() => fn())
			.then((v) => validateVal(v));
		effectMap.set(key, p);
		try {
			return await p;
		} catch (err) {
			if (effectMap.get(key) === p) {
				effectMap.delete(key);
			}
			throw err;
		}
	}

	private send(msg: WorkerMessage): void {
		const line = `${stringifyLosslessJson(msg)}\n`;
		const byteLen = Buffer.byteLength(line, "utf8");
		if (byteLen > MAX_NDJSON_LINE_BYTES) {
			throw new RangeError(
				`outbound NDJSON line exceeds ${MAX_NDJSON_LINE_BYTES} bytes (${byteLen})`,
			);
		}
		process.stdout.write(line, "utf8");
	}

	private sendBoundedUnknown(
		attemptId: string,
		instanceId: string,
		emitterEpoch: bigint,
		reason: string,
	): void {
		// Compute exact remaining byte budget after envelope metadata so fallback NEVER exceeds cap or crashes (P0-01!).
		const baseLine = `${stringifyLosslessJson({
			msg_type: "Unknown",
			attempt_id: attemptId,
			instance_id: instanceId,
			emitter_epoch: emitterEpoch,
			reason: "",
		})}\n`;
		const baseBytes = Buffer.byteLength(baseLine, "utf8");
		if (baseBytes > MAX_NDJSON_LINE_BYTES) {
			process.stderr.write(
				`mneme_worker: cannot emit fallback Unknown (envelope metadata alone is ${baseBytes}B > ${MAX_NDJSON_LINE_BYTES}B)\n`,
			);
			return;
		}
		const budget = Math.min(
			MAX_FALLBACK_REASON_BYTES,
			MAX_NDJSON_LINE_BYTES - baseBytes,
		);
		let candidate = truncateUtf8(reason, budget);
		while (true) {
			const line = `${stringifyLosslessJson({
				msg_type: "Unknown",
				attempt_id: attemptId,
				instance_id: instanceId,
				emitter_epoch: emitterEpoch,
				reason: candidate,
			})}\n`;
			if (Buffer.byteLength(line, "utf8") <= MAX_NDJSON_LINE_BYTES) {
				process.stdout.write(line, "utf8");
				return;
			}
			if (candidate.length === 0) return;
			candidate = candidate.slice(0, Math.floor(candidate.length / 2));
		}
	}

	private parseInvokeMessage(raw: Record<string, unknown>): InvokeContext {
		const attempt_id = requireStr(raw.attempt_id, "Invoke.attempt_id");
		const instance_id = requireStr(raw.instance_id, "Invoke.instance_id");
		const op_id = validateOpId(raw.op_id, "Invoke.op_id");
		const effect_id = requireStr(raw.effect_id, "Invoke.effect_id");
		const contract_ver = requireU32(raw.contract_ver, "Invoke.contract_ver");
		const fencing_epoch = requireU64(raw.fencing_epoch, "Invoke.fencing_epoch");
		let dedup_key: string | null = null;
		if (raw.dedup_key !== undefined && raw.dedup_key !== null) {
			dedup_key = requireStr(raw.dedup_key, "Invoke.dedup_key");
		}
		const deadline_ms = requireU64(raw.deadline_ms, "Invoke.deadline_ms");
		const input = validateVal(raw.input);
		const blob_refs: BlobRef[] = [];
		if (raw.blob_refs !== undefined) {
			if (!Array.isArray(raw.blob_refs)) {
				throw new TypeError("Invoke.blob_refs must be array");
			}
			for (const b of raw.blob_refs) {
				blob_refs.push(validateBlobRef(b, "Invoke.blob_refs[]"));
			}
		}
		return new InvokeContext(
			{
				attempt_id,
				instance_id,
				op_id,
				effect_id,
				contract_ver,
				fencing_epoch,
				dedup_key,
				deadline_ms,
				input,
				blob_refs,
			},
			(m) => this.send(m),
		);
	}

	private recordCancel(
		instanceId: string,
		attemptId: string,
		epoch: bigint,
	): void {
		const key = cancelRegistryKey(instanceId, attemptId, epoch);
		const active = this.activeContexts.get(key);
		if (active) {
			active.markCancelled();
			return;
		}
		// Never silently evict pending cancellations (P1-07!)
		this.pendingCancels.add(key);
	}

	private async dispatchInvoke(raw: Record<string, unknown>): Promise<void> {
		let ctx: InvokeContext;
		try {
			ctx = this.parseInvokeMessage(raw);
		} catch (err) {
			process.stderr.write(
				`mneme_worker: malformed Invoke envelope: ${String(err)}\n`,
			);
			return;
		}

		const key = cancelRegistryKey(
			ctx.instanceId,
			ctx.attemptId,
			ctx.fencingEpoch,
		);
		if (this.pendingCancels.delete(key)) {
			try {
				this.send({
					msg_type: "Failed",
					attempt_id: ctx.attemptId,
					instance_id: ctx.instanceId,
					emitter_epoch: ctx.fencingEpoch,
					error: valStr("CANCELLED"),
				});
			} catch (sendErr) {
				process.stderr.write(
					`mneme_worker: failed sending CANCELLED: ${safeErrorString(sendErr)}\n`,
				);
			}
			return;
		}

		const handler = this.handlers.get(ctx.effectId);
		if (!handler) {
			try {
				this.send({
					msg_type: "Failed",
					attempt_id: ctx.attemptId,
					instance_id: ctx.instanceId,
					emitter_epoch: ctx.fencingEpoch,
					error: valStr(`UNREGISTERED_EFFECT:${ctx.effectId}`),
				});
			} catch (sendErr) {
				this.sendBoundedUnknown(
					ctx.attemptId,
					ctx.instanceId,
					ctx.fencingEpoch,
					`UNREGISTERED_EFFECT_SEND_ERROR:${safeErrorString(sendErr)}`,
				);
			}
			return;
		}

		this.activeContexts.set(key, ctx);
		let rawResult: HandlerReturn;
		try {
			rawResult = await handler(ctx);
		} catch (err) {
			// Failure-safe error classification & fallback: even malformed prototypes
			// (`Object.create(WorkerUnknownError.prototype)`), revoked Proxies, or null-prototype
			// throws can NEVER escape or terminate the worker loop (closes P0-01!).
			let failedVal: MnemeVal | null = null;
			let unknownReason: string | null = null;
			try {
				if (err instanceof WorkerFailedError) {
					failedVal = validateVal(err.errorVal);
				} else if (
					err instanceof WorkerUnknownError &&
					typeof err.reason === "string"
				) {
					unknownReason = err.reason;
				}
			} catch {
				// Classification or field validation threw -> fall through to bounded Unknown.
			}

			try {
				if (failedVal !== null) {
					try {
						this.send({
							msg_type: "Failed",
							attempt_id: ctx.attemptId,
							instance_id: ctx.instanceId,
							emitter_epoch: ctx.fencingEpoch,
							error: failedVal,
						});
					} catch (sendErr) {
						this.sendBoundedUnknown(
							ctx.attemptId,
							ctx.instanceId,
							ctx.fencingEpoch,
							`FAILED_ENVELOPE_SEND_ERROR:${safeErrorString(sendErr)}`,
						);
					}
				} else if (unknownReason !== null) {
					this.sendBoundedUnknown(
						ctx.attemptId,
						ctx.instanceId,
						ctx.fencingEpoch,
						unknownReason,
					);
				} else {
					this.sendBoundedUnknown(
						ctx.attemptId,
						ctx.instanceId,
						ctx.fencingEpoch,
						`TS_EXCEPTION:${safeErrorString(err)}`,
					);
				}
			} catch {
				this.sendBoundedUnknown(
					ctx.attemptId,
					ctx.instanceId,
					ctx.fencingEpoch,
					"WORKER_INTERNAL_FALLBACK",
				);
			}
			this.activeContexts.delete(key);
			return;
		}

		try {
			const output = isCompletedResult(rawResult)
				? validateVal(rawResult.output)
				: validateVal(rawResult);
			const blob_refs = isCompletedResult(rawResult)
				? rawResult.blobRefs.map((b) =>
						validateBlobRef(b, "Completed.blob_refs[]"),
					)
				: [];
			this.send({
				msg_type: "Completed",
				attempt_id: ctx.attemptId,
				instance_id: ctx.instanceId,
				emitter_epoch: ctx.fencingEpoch,
				output,
				blob_refs,
			});
		} catch (encErr) {
			// Side effect may already have committed -> bounded Unknown!
			this.sendBoundedUnknown(
				ctx.attemptId,
				ctx.instanceId,
				ctx.fencingEpoch,
				`RESPONSE_ENCODE_ERROR:${safeErrorString(encErr)}`,
			);
		} finally {
			this.activeContexts.delete(key);
		}
	}

	serveForever(): Promise<void> {
		return new Promise<void>((resolve) => {
			const decoder = new TextDecoder("utf-8", { fatal: true });
			const invokeQueue: Record<string, unknown>[] = [];
			let queueHead = 0;
			let draining = false;
			let stdinEnded = false;

			// Incremental byte-bounded NDJSON framer: O(1) memory on oversized frames & O(N) chunk framing!
			let lineChunks: NodeBuffer[] = [];
			let bufferedBytes = 0;
			let discardingOversized = false;

			const resetLine = (): void => {
				lineChunks = [];
				bufferedBytes = 0;
			};

			const finishIfDone = (): void => {
				if (stdinEnded && !draining && queueHead >= invokeQueue.length) {
					resolve();
				}
			};

			const drainQueue = (): void => {
				if (draining) return;
				draining = true;
				void (async () => {
					while (queueHead < invokeQueue.length) {
						const next = invokeQueue[queueHead++];
						if (queueHead >= 64 && queueHead * 2 >= invokeQueue.length) {
							invokeQueue.splice(0, queueHead);
							queueHead = 0;
						}
						if (next) {
							await this.dispatchInvoke(next);
						}
					}
					invokeQueue.length = 0;
					queueHead = 0;
					draining = false;
					finishIfDone();
				})();
			};

			const processLineBytes = (frameWithoutLf: NodeBuffer): void => {
				let slice = frameWithoutLf;
				if (slice.byteLength > 0 && slice[slice.byteLength - 1] === 0x0d) {
					slice = slice.subarray(0, slice.byteLength - 1);
				}
				let text: string;
				try {
					text = decoder.decode(slice).trim();
				} catch (err) {
					process.stderr.write(`mneme_worker: invalid UTF-8: ${String(err)}\n`);
					return;
				}
				if (!text) return;
				let parsed: unknown;
				try {
					parsed = parseLosslessJson(text);
				} catch (err) {
					process.stderr.write(`mneme_worker: invalid JSON: ${String(err)}\n`);
					return;
				}
				if (!isPlainRecord(parsed)) {
					process.stderr.write("mneme_worker: envelope must be JSON object\n");
					return;
				}
				const msgType = parsed.msg_type;
				if (msgType === "CancelRequested") {
					try {
						const aid = requireStr(
							parsed.attempt_id,
							"CancelRequested.attempt_id",
						);
						const iid = requireStr(
							parsed.instance_id,
							"CancelRequested.instance_id",
						);
						const ep = requireU64(
							parsed.emitter_epoch,
							"CancelRequested.emitter_epoch",
						);
						this.recordCancel(iid, aid, ep);
					} catch (err) {
						process.stderr.write(
							`mneme_worker: invalid CancelRequested: ${String(err)}\n`,
						);
					}
					return;
				}
				if (msgType === "Invoke") {
					invokeQueue.push(parsed);
					drainQueue();
				} else {
					const label =
						typeof msgType === "string" ? msgType : safeErrorString(msgType);
					process.stderr.write(
						`mneme_worker: ignoring unexpected msg_type=${label}\n`,
					);
				}
			};

			process.stdin.on("data", (chunk: Uint8Array | string) => {
				const bytes =
					typeof chunk === "string"
						? Buffer.from(chunk, "utf8")
						: Buffer.from(chunk);
				let offset = 0;
				while (offset < bytes.byteLength) {
					const nlIdx = bytes.indexOf(0x0a, offset);
					if (discardingOversized) {
						if (nlIdx === -1) return;
						discardingOversized = false;
						offset = nlIdx + 1;
						continue;
					}
					if (nlIdx === -1) {
						const rem = bytes.subarray(offset);
						if (bufferedBytes + rem.byteLength > MAX_NDJSON_LINE_BYTES) {
							resetLine();
							discardingOversized = true;
							process.stderr.write(
								`mneme_worker: inbound line exceeded ${MAX_NDJSON_LINE_BYTES} bytes\n`,
							);
							return;
						}
						if (rem.byteLength > 0) {
							lineChunks.push(rem);
							bufferedBytes += rem.byteLength;
						}
						return;
					}
					// Including the `\n` byte, total frame must be <= MAX_NDJSON_LINE_BYTES (P1-10!)
					const partLen = nlIdx - offset;
					if (bufferedBytes + partLen + 1 > MAX_NDJSON_LINE_BYTES) {
						resetLine();
						process.stderr.write(
							`mneme_worker: inbound line exceeded ${MAX_NDJSON_LINE_BYTES} bytes\n`,
						);
						offset = nlIdx + 1;
						continue;
					}
					const part = bytes.subarray(offset, nlIdx);
					let frame: NodeBuffer;
					if (bufferedBytes === 0) {
						frame = part;
					} else {
						if (part.byteLength > 0) {
							lineChunks.push(part);
						}
						frame = Buffer.concat(lineChunks);
						resetLine();
					}
					offset = nlIdx + 1;
					processLineBytes(frame);
				}
			});

			process.stdin.on("end", () => {
				if (!discardingOversized && bufferedBytes > 0) {
					const frame =
						lineChunks.length === 1 ? lineChunks[0] : Buffer.concat(lineChunks);
					resetLine();
					if (frame) {
						processLineBytes(frame);
					}
				}
				stdinEnded = true;
				finishIfDone();
			});

			process.stdin.on("error", (err) => {
				process.stderr.write(`mneme_worker: stdin error: ${String(err)}\n`);
				stdinEnded = true;
				finishIfDone();
			});
		});
	}
}

function parseCommittedItems(args: string[]): Set<string> {
	const items = new Set<string>();
	for (let i = 0; i < args.length; i++) {
		const arg = args[i];
		if (arg === "--committed-items" && i + 1 < args.length) {
			for (const k of args[i + 1].split(",")) {
				const trimmed = k.trim();
				if (trimmed) items.add(trimmed);
			}
		} else if (arg?.startsWith("--committed-items=")) {
			for (const k of arg.slice("--committed-items=".length).split(",")) {
				const trimmed = k.trim();
				if (trimmed) items.add(trimmed);
			}
		}
	}
	return items;
}

async function runExampleBilling(honest: boolean): Promise<void> {
	const worker = new MnemeWorker();
	let chargeCount = 0;
	let refundCount = 0;
	const committedItems = parseCommittedItems(process.argv.slice(2));

	worker.register("billing.charge", async (ctx) => {
		ctx.emitEvent(valStr("charging_in_typescript"), {
			streamId: "progress",
			decisionBearing: false,
			isFinal: false,
		});
		ctx.emitEvent(
			valRecord({ stage: valStr("authorized"), lang: valStr("typescript") }),
			{
				streamId: "progress",
				decisionBearing: true,
				isFinal: true,
			},
		);
		const doCharge = (): MnemeVal => {
			chargeCount += 1;
			committedItems.add(ctx.opId.business_key);
			return valRecord({
				charged: valBool(true),
				lang: valStr("typescript"),
				charge_seq: valInt(chargeCount),
				dedup_key: valStr(ctx.dedupKey ?? ""),
			});
		};
		return honest ? await worker.idempotentGetOrRun(ctx, doCharge) : doCharge();
	});

	worker.register("billing.query_charge", (ctx) => {
		let key = ctx.opId.business_key;
		if (
			typeof ctx.inputVal === "object" &&
			ctx.inputVal !== null &&
			"Record" in ctx.inputVal
		) {
			const rec = ctx.inputVal.Record;
			const itemVal = rec.item_key ?? rec.order_id;
			if (
				typeof itemVal === "object" &&
				itemVal !== null &&
				"Str" in itemVal &&
				typeof itemVal.Str === "string"
			) {
				key = itemVal.Str;
			}
		}
		return valRecord({
			committed: valBool(committedItems.has(key)),
			item_key: valStr(key),
			lang: valStr("typescript"),
		});
	});

	worker.register("billing.refund", async (ctx) => {
		const doRefund = (): MnemeVal => {
			refundCount += 1;
			return valRecord({
				refunded: valBool(true),
				lang: valStr("typescript"),
				refund_seq: valInt(refundCount),
				dedup_key: valStr(ctx.dedupKey ?? ""),
			});
		};
		return honest ? await worker.idempotentGetOrRun(ctx, doRefund) : doRefund();
	});

	await worker.serveForever();
}

const argv = process.argv.slice(2);
if (argv.includes("--example-billing")) {
	void runExampleBilling(true);
} else if (argv.includes("--example-billing-lying")) {
	void runExampleBilling(false);
}
