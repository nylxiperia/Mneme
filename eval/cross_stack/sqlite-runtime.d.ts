declare namespace process {
	const argv: string[];
	const stdout: { write(chunk: string): boolean };
	const stderr: { write(chunk: string): boolean };
	function exit(code?: number): never;
}

declare module "bun:sqlite" {
	export class Database {
		constructor(filename?: string);
		exec(sql: string): void;
		query(sql: string): {
			run(...params: unknown[]): void;
			all(...params: unknown[]): Record<string, unknown>[];
			get(...params: unknown[]): Record<string, unknown> | null;
		};
		close(): void;
	}
}

declare module "node:sqlite" {
	export class DatabaseSync {
		constructor(filename: string);
		exec(sql: string): void;
		prepare(sql: string): {
			run(...params: unknown[]): void;
			all(...params: unknown[]): Record<string, unknown>[];
			get(...params: unknown[]): Record<string, unknown> | undefined;
		};
		close(): void;
	}
}
