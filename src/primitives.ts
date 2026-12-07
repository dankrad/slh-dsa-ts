/**
 * Verified constant-time FIPS 180-4 (SHA-256, SHA-512), FIPS 198-1 (HMAC),
 * and FIPS 202 (SHAKE256) primitives backed by Lean-verified WebAssembly.
 */

import { PRIMITIVES_WASM_BYTES } from './primitives-wasm-bytes.js';

export interface Primitives {
  readonly sha256: (data: Uint8Array) => Uint8Array;
  readonly sha512: (data: Uint8Array) => Uint8Array;
  readonly shake256: (data: Uint8Array, outLen: number) => Uint8Array;
  readonly hmacSha256: (key: Uint8Array, data: Uint8Array) => Uint8Array;
  readonly hmacSha512: (key: Uint8Array, data: Uint8Array) => Uint8Array;
  readonly bytesEqual: (a: Uint8Array, b: Uint8Array) => boolean;
}

interface PrimitivesWasmExports {
  readonly memory: WebAssembly.Memory;
  readonly sha256_core: (msgPtr: number, msgLen: number, outPtr: number) => void;
  readonly sha512_core: (msgPtr: number, msgLen: number, outPtr: number) => void;
  readonly shake256_core: (msgPtr: number, msgLen: number, outPtr: number, outLen: number) => void;
  readonly hmac_sha256_core: (
    keyPtr: number,
    keyLen: number,
    msgPtr: number,
    msgLen: number,
    outPtr: number,
  ) => void;
  readonly hmac_sha512_core: (
    keyPtr: number,
    keyLen: number,
    msgPtr: number,
    msgLen: number,
    outPtr: number,
  ) => void;
  readonly bytes_equal_core: (aPtr: number, aLen: number, bPtr: number, bLen: number) => number;
}

const IO_BASE = 65536;
const PAGE_SIZE = 65536;
const MAX_IO_END = 0x7fff0000;

const wasmModule = new WebAssembly.Module(PRIMITIVES_WASM_BYTES);
const wasmInstance = new WebAssembly.Instance(wasmModule);
const wasmExports = wasmInstance.exports as unknown as PrimitivesWasmExports;
let memView = new Uint8Array(wasmExports.memory.buffer);

function ensureCapacity(endOffset: number): Uint8Array {
  if (endOffset > MAX_IO_END) {
    throw new RangeError(`WebAssembly primitive I/O exceeds linear memory limit (${endOffset})`);
  }
  const curBytes = wasmExports.memory.buffer.byteLength;
  if (endOffset > curBytes) {
    const deltaPages = Math.ceil((endOffset - curBytes) / PAGE_SIZE);
    wasmExports.memory.grow(deltaPages);
    memView = new Uint8Array(wasmExports.memory.buffer);
  } else if (memView.buffer !== wasmExports.memory.buffer) {
    memView = new Uint8Array(wasmExports.memory.buffer);
  }
  return memView;
}

export function sha256Core(data: Uint8Array): Uint8Array {
  const msgPtr = IO_BASE;
  const outPtr = msgPtr + data.length;
  const end = outPtr + 32;
  const view = ensureCapacity(end);
  try {
    view.set(data, msgPtr);
    wasmExports.sha256_core(msgPtr, data.length, outPtr);
    return view.slice(outPtr, end);
  } finally {
    view.fill(0, IO_BASE, end);
  }
}

export function sha512Core(data: Uint8Array): Uint8Array {
  const msgPtr = IO_BASE;
  const outPtr = msgPtr + data.length;
  const end = outPtr + 64;
  const view = ensureCapacity(end);
  try {
    view.set(data, msgPtr);
    wasmExports.sha512_core(msgPtr, data.length, outPtr);
    return view.slice(outPtr, end);
  } finally {
    view.fill(0, IO_BASE, end);
  }
}

export function shake256Core(data: Uint8Array, outLen: number): Uint8Array {
  if (!Number.isSafeInteger(outLen) || outLen < 0) {
    throw new RangeError(`Invalid SHAKE256 output length: ${outLen}`);
  }
  const msgPtr = IO_BASE;
  const outPtr = msgPtr + data.length;
  const end = outPtr + outLen;
  const view = ensureCapacity(end);
  try {
    view.set(data, msgPtr);
    wasmExports.shake256_core(msgPtr, data.length, outPtr, outLen);
    return view.slice(outPtr, end);
  } finally {
    view.fill(0, IO_BASE, end);
  }
}

export function hmacSha256Core(key: Uint8Array, data: Uint8Array): Uint8Array {
  const keyPtr = IO_BASE;
  const msgPtr = keyPtr + key.length;
  const outPtr = msgPtr + data.length;
  const end = outPtr + 32;
  const view = ensureCapacity(end);
  try {
    view.set(key, keyPtr);
    view.set(data, msgPtr);
    wasmExports.hmac_sha256_core(keyPtr, key.length, msgPtr, data.length, outPtr);
    return view.slice(outPtr, end);
  } finally {
    view.fill(0, IO_BASE, end);
  }
}

export function hmacSha512Core(key: Uint8Array, data: Uint8Array): Uint8Array {
  const keyPtr = IO_BASE;
  const msgPtr = keyPtr + key.length;
  const outPtr = msgPtr + data.length;
  const end = outPtr + 64;
  const view = ensureCapacity(end);
  try {
    view.set(key, keyPtr);
    view.set(data, msgPtr);
    wasmExports.hmac_sha512_core(keyPtr, key.length, msgPtr, data.length, outPtr);
    return view.slice(outPtr, end);
  } finally {
    view.fill(0, IO_BASE, end);
  }
}

export function bytesEqualCore(a: Uint8Array, b: Uint8Array): boolean {
  const aPtr = IO_BASE;
  const bPtr = aPtr + a.length;
  const end = bPtr + b.length;
  const view = ensureCapacity(end);
  try {
    view.set(a, aPtr);
    view.set(b, bPtr);
    return wasmExports.bytes_equal_core(aPtr, a.length, bPtr, b.length) === 1;
  } finally {
    view.fill(0, IO_BASE, end);
  }
}

export const VERIFIED_PRIMITIVES: Primitives = Object.freeze({
  sha256: sha256Core,
  sha512: sha512Core,
  shake256: shake256Core,
  hmacSha256: hmacSha256Core,
  hmacSha512: hmacSha512Core,
  bytesEqual: bytesEqualCore,
});
