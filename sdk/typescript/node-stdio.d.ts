// Minimal ambient declarations for standard Node/Bun stdio & fs APIs so `tsc --noEmit`
// runs cleanly with zero `node_modules` installed.
declare module "node:fs" {
  export interface Stats {
    isDirectory(): boolean;
    isFile(): boolean;
    isSymbolicLink(): boolean;
  }
  export function lstatSync(path: string): Stats;
  export function readFileSync(path: string): Uint8Array;
}

declare module "node:path" {
  export function join(...paths: string[]): string;
}

declare interface NodeBuffer extends Uint8Array {
  toString(encoding?: string, start?: number, end?: number): string;
  indexOf(value: number, byteOffset?: number): number;
  subarray(start?: number, end?: number): NodeBuffer;
}

declare const Buffer: {
  byteLength(str: string, encoding?: string): number;
  from(input: string, encoding?: string): NodeBuffer;
  from(input: Uint8Array): NodeBuffer;
  concat(list: Uint8Array[]): NodeBuffer;
};

declare const process: {
  readonly argv: string[];
  readonly stdin: {
    on(event: "data", listener: (chunk: Uint8Array | string) => void): void;
    on(event: "end", listener: () => void): void;
    on(event: "error", listener: (err: unknown) => void): void;
  };
  readonly stdout: { write(chunk: string | Uint8Array, encoding?: string): boolean };
  readonly stderr: { write(chunk: string, encoding?: string): boolean };
};

declare class TextDecoder {
  constructor(label?: string, options?: { fatal?: boolean; ignoreBOM?: boolean });
  decode(input?: Uint8Array): string;
}
