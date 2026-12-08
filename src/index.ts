/** FIPS 205 SLH-DSA public API backed by a Lean-verified constant-time WebAssembly module. */

import { randomFillSync } from 'node:crypto';
import { getParameters, PARAMETER_NAMES, PARAMETERS } from './params.js';
import type { HashFamily, Parameters, ParameterName } from './params.js';
import { VERIFIED_PRIMITIVES } from './primitives.js';
import { SLH_DSA_WASM_BYTES } from './slh-dsa-wasm-bytes.js';

export { PARAMETER_NAMES, PARAMETERS, getParameters, VERIFIED_PRIMITIVES };
export type { HashFamily, ParameterName, Parameters };

export interface KeyPair {
  /** SK.seed || SK.prf || PK.seed || PK.root (4n bytes). */
  secretKey: Uint8Array;
  /** PK.seed || PK.root (2n bytes). */
  publicKey: Uint8Array;
}

export interface SignOptions {
  /** Arbitrary bytes, at most 255. Empty by default. */
  context?: Uint8Array;
  /**
   * Omitted: fresh randomBytes(n), i.e. hedged signing.
   * 'deterministic': use PK.seed as opt_rand (FIPS 205 deterministic mode).
   * Uint8Array: caller-supplied n-byte opt_rand; never a PRNG seed.
   */
  randomness?: Uint8Array | 'deterministic';
}

interface SlhDsaWasmExports {
  readonly memory: WebAssembly.Memory;
  readonly slh_keygen_internal: (
    paramId: number,
    skSeedPtr: number,
    skPrfPtr: number,
    pkSeedPtr: number,
    skOutPtr: number,
    pkOutPtr: number,
  ) => void;
  readonly slh_prfmsg_init: (
    paramId: number,
    skPtr: number,
    addrndPtr: number,
    ctxPtr: number,
    ctxLen: number,
    useCtx: number,
  ) => void;
  readonly slh_stream_update: (paramId: number, chunkPtr: number, chunkLen: number) => void;
  readonly slh_prfmsg_final: (paramId: number) => void;
  readonly slh_hmsg_init: (
    paramId: number,
    rPtr: number,
    pkPtr: number,
    ctxPtr: number,
    ctxLen: number,
    useCtx: number,
    useSavedR: number,
  ) => void;
  readonly slh_hmsg_final: (paramId: number) => void;
  readonly slh_sign_finish: (paramId: number, skPtr: number, sigOutPtr: number) => void;
  readonly slh_verify_finish: (paramId: number, sigPtr: number, pkPtr: number) => number;
  readonly slh_zero_scratch: () => void;
}

const PARAMETER_IDS: Readonly<Record<ParameterName, number>> = Object.freeze({
  'SLH-DSA-SHA2-128s': 0,
  'SLH-DSA-SHA2-128f': 1,
  'SLH-DSA-SHA2-192s': 2,
  'SLH-DSA-SHA2-192f': 3,
  'SLH-DSA-SHA2-256s': 4,
  'SLH-DSA-SHA2-256f': 5,
  'SLH-DSA-SHAKE-128s': 6,
  'SLH-DSA-SHAKE-128f': 7,
  'SLH-DSA-SHAKE-192s': 8,
  'SLH-DSA-SHAKE-192f': 9,
  'SLH-DSA-SHAKE-256s': 10,
  'SLH-DSA-SHAKE-256f': 11,
});

const EMPTY = new Uint8Array(0);
const IO_BASE = 65536;
const IO_CHUNK = 65536;
const CHUNK_SIZE = 65536;
const IO_SIG = 131072;
const IO_SK = 196608;
const IO_PK = 196736;
const IO_RAND = 196800;
const IO_CTX = 196864;
const IO_END = 197120;

const wasmModule = new WebAssembly.Module(SLH_DSA_WASM_BYTES);
const wasmInstance = new WebAssembly.Instance(wasmModule);
const wasmExports = wasmInstance.exports as unknown as SlhDsaWasmExports;
const memView = new Uint8Array(wasmExports.memory.buffer);

function assertBytes(value: Uint8Array, label: string, length?: number): void {
  if (!(value instanceof Uint8Array)) {
    throw new TypeError(`${label} must be a Uint8Array`);
  }
  if (length !== undefined && value.length !== length) {
    throw new RangeError(`${label} must be exactly ${length} bytes`);
  }
}

function streamMessage(paramId: number, msg: Uint8Array): void {
  let off = 0;
  while (off < msg.length) {
    const rem = msg.length - off;
    const chunkLen = rem < CHUNK_SIZE ? rem : CHUNK_SIZE;
    memView.set(msg.subarray(off, off + chunkLen), IO_CHUNK);
    wasmExports.slh_stream_update(paramId, IO_CHUNK, chunkLen);
    off = off + chunkLen;
  }
}

export function keygenInternal(
  name: ParameterName,
  skSeed: Uint8Array,
  skPrf: Uint8Array,
  pkSeed: Uint8Array,
): KeyPair {
  const p = getParameters(name);
  const pid = PARAMETER_IDS[name];
  assertBytes(skSeed, 'skSeed', p.n);
  assertBytes(skPrf, 'skPrf', p.n);
  assertBytes(pkSeed, 'pkSeed', p.n);
  try {
    memView.set(skSeed, IO_CHUNK);
    memView.set(skPrf, IO_CHUNK + p.n);
    memView.set(pkSeed, IO_CHUNK + 2 * p.n);
    wasmExports.slh_keygen_internal(
      pid,
      IO_CHUNK,
      IO_CHUNK + p.n,
      IO_CHUNK + 2 * p.n,
      IO_SK,
      IO_PK,
    );
    const secretKey = memView.slice(IO_SK, IO_SK + p.secretKeyBytes);
    const publicKey = memView.slice(IO_PK, IO_PK + p.publicKeyBytes);
    return { secretKey, publicKey };
  } finally {
    wasmExports.slh_zero_scratch();
    memView.fill(0, IO_BASE, IO_END);
  }
}

export function keygen(name: ParameterName): KeyPair {
  const p = getParameters(name);
  const pid = PARAMETER_IDS[name];
  try {
    randomFillSync(memView, IO_CHUNK, p.n);
    randomFillSync(memView, IO_CHUNK + p.n, p.n);
    randomFillSync(memView, IO_CHUNK + 2 * p.n, p.n);
    wasmExports.slh_keygen_internal(
      pid,
      IO_CHUNK,
      IO_CHUNK + p.n,
      IO_CHUNK + 2 * p.n,
      IO_SK,
      IO_PK,
    );
    const secretKey = memView.slice(IO_SK, IO_SK + p.secretKeyBytes);
    const publicKey = memView.slice(IO_PK, IO_PK + p.publicKeyBytes);
    return { secretKey, publicKey };
  } finally {
    wasmExports.slh_zero_scratch();
    memView.fill(0, IO_BASE, IO_END);
  }
}

export function signInternal(
  name: ParameterName,
  message: Uint8Array,
  secretKey: Uint8Array,
  optRand?: Uint8Array,
): Uint8Array {
  const p = getParameters(name);
  const pid = PARAMETER_IDS[name];
  assertBytes(message, 'message');
  assertBytes(secretKey, 'secretKey', p.secretKeyBytes);
  const randomness =
    optRand === undefined ? secretKey.subarray(2 * p.n, 3 * p.n) : optRand;
  assertBytes(randomness, 'optRand', p.n);
  try {
    memView.set(secretKey, IO_SK);
    memView.set(randomness, IO_RAND);
    wasmExports.slh_prfmsg_init(pid, IO_SK, IO_RAND, IO_CTX, 0, 0);
    streamMessage(pid, message);
    wasmExports.slh_prfmsg_final(pid);
    wasmExports.slh_hmsg_init(pid, 0, IO_SK, IO_CTX, 0, 0, 1);
    streamMessage(pid, message);
    wasmExports.slh_hmsg_final(pid);
    wasmExports.slh_sign_finish(pid, IO_SK, IO_SIG);
    return memView.slice(IO_SIG, IO_SIG + p.signatureBytes);
  } finally {
    wasmExports.slh_zero_scratch();
    memView.fill(0, IO_BASE, IO_END);
  }
}

export function sign(
  name: ParameterName,
  message: Uint8Array,
  secretKey: Uint8Array,
  options: SignOptions = {},
): Uint8Array {
  const p = getParameters(name);
  const pid = PARAMETER_IDS[name];
  assertBytes(message, 'message');
  assertBytes(secretKey, 'secretKey', p.secretKeyBytes);
  const context = options.context === undefined ? EMPTY : options.context;
  assertBytes(context, 'context');
  if (context.length > 255) {
    throw new RangeError('context must contain at most 255 bytes');
  }
  const isHedged = options.randomness === undefined;
  const randomness =
    options.randomness === 'deterministic'
      ? secretKey.subarray(2 * p.n, 3 * p.n)
      : isHedged
        ? EMPTY
        : options.randomness;
  if (!isHedged) {
    assertBytes(randomness as Uint8Array, 'randomness', p.n);
  }
  try {
    memView.set(secretKey, IO_SK);
    if (isHedged) {
      randomFillSync(memView, IO_RAND, p.n);
    } else {
      memView.set(randomness as Uint8Array, IO_RAND);
    }
    memView.set(context, IO_CTX);
    wasmExports.slh_prfmsg_init(pid, IO_SK, IO_RAND, IO_CTX, context.length, 1);
    streamMessage(pid, message);
    wasmExports.slh_prfmsg_final(pid);
    wasmExports.slh_hmsg_init(pid, 0, IO_SK, IO_CTX, context.length, 1, 1);
    streamMessage(pid, message);
    wasmExports.slh_hmsg_final(pid);
    wasmExports.slh_sign_finish(pid, IO_SK, IO_SIG);
    return memView.slice(IO_SIG, IO_SIG + p.signatureBytes);
  } finally {
    wasmExports.slh_zero_scratch();
    memView.fill(0, IO_BASE, IO_END);
  }
}

export function verifyInternal(
  name: ParameterName,
  message: Uint8Array,
  signature: Uint8Array,
  publicKey: Uint8Array,
): boolean {
  const p = getParameters(name);
  const pid = PARAMETER_IDS[name];
  if (
    !(message instanceof Uint8Array) ||
    !(signature instanceof Uint8Array) ||
    !(publicKey instanceof Uint8Array) ||
    publicKey.length !== p.publicKeyBytes ||
    signature.length !== p.signatureBytes
  ) {
    return false;
  }
  try {
    memView.set(signature, IO_SIG);
    memView.set(publicKey, IO_PK);
    wasmExports.slh_hmsg_init(pid, IO_SIG, IO_PK, IO_CTX, 0, 0, 0);
    streamMessage(pid, message);
    wasmExports.slh_hmsg_final(pid);
    return wasmExports.slh_verify_finish(pid, IO_SIG, IO_PK) === 1;
  } finally {
    wasmExports.slh_zero_scratch();
    memView.fill(0, IO_BASE, IO_END);
  }
}

export function verify(
  name: ParameterName,
  message: Uint8Array,
  signature: Uint8Array,
  publicKey: Uint8Array,
  context: Uint8Array = EMPTY,
): boolean {
  const p = getParameters(name);
  const pid = PARAMETER_IDS[name];
  if (
    !(message instanceof Uint8Array) ||
    !(signature instanceof Uint8Array) ||
    !(publicKey instanceof Uint8Array) ||
    !(context instanceof Uint8Array) ||
    publicKey.length !== p.publicKeyBytes ||
    signature.length !== p.signatureBytes ||
    context.length > 255
  ) {
    return false;
  }
  try {
    memView.set(signature, IO_SIG);
    memView.set(publicKey, IO_PK);
    memView.set(context, IO_CTX);
    wasmExports.slh_hmsg_init(pid, IO_SIG, IO_PK, IO_CTX, context.length, 1, 0);
    streamMessage(pid, message);
    wasmExports.slh_hmsg_final(pid);
    return wasmExports.slh_verify_finish(pid, IO_SIG, IO_PK) === 1;
  } finally {
    wasmExports.slh_zero_scratch();
    memView.fill(0, IO_BASE, IO_END);
  }
}
