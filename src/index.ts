/** FIPS 205 SLH-DSA public API shell around the verified CoreTS core. */

import { createHash, createHmac, randomBytes, timingSafeEqual } from 'node:crypto';
import { getParameters, PARAMETER_NAMES, PARAMETERS } from './params.js';
import type { HashFamily, Parameters, ParameterName } from './params.js';
import {
  keygenInternalCore,
  signCore,
  signInternalCore,
  verifyCore,
  verifyInternalCore,
} from './core.js';
import type { Primitives } from './core.js';

export { PARAMETER_NAMES, PARAMETERS, getParameters };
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

const EMPTY = new Uint8Array(0);

const NODE_PRIMITIVES: Primitives = Object.freeze({
  sha256: (data: Uint8Array): Uint8Array => createHash('sha256').update(data).digest(),
  sha512: (data: Uint8Array): Uint8Array => createHash('sha512').update(data).digest(),
  shake256: (data: Uint8Array, outLen: number): Uint8Array =>
    createHash('shake256', { outputLength: outLen }).update(data).digest(),
  hmacSha256: (key: Uint8Array, data: Uint8Array): Uint8Array =>
    createHmac('sha256', key).update(data).digest(),
  hmacSha512: (key: Uint8Array, data: Uint8Array): Uint8Array =>
    createHmac('sha512', key).update(data).digest(),
  bytesEqual: (a: Uint8Array, b: Uint8Array): boolean =>
    a.length === b.length && timingSafeEqual(a, b),
});

function assertBytes(value: Uint8Array, label: string, length?: number): void {
  if (!(value instanceof Uint8Array)) throw new TypeError(`${label} must be a Uint8Array`);
  if (length !== undefined && value.length !== length) {
    throw new RangeError(`${label} must be exactly ${length} bytes`);
  }
}

export function keygenInternal(
  name: ParameterName,
  skSeed: Uint8Array,
  skPrf: Uint8Array,
  pkSeed: Uint8Array,
): KeyPair {
  const p = getParameters(name);
  assertBytes(skSeed, 'skSeed', p.n);
  assertBytes(skPrf, 'skPrf', p.n);
  assertBytes(pkSeed, 'pkSeed', p.n);
  return keygenInternalCore(NODE_PRIMITIVES, p, skSeed, skPrf, pkSeed);
}

export function keygen(name: ParameterName): KeyPair {
  const { n } = getParameters(name);
  return keygenInternal(name, randomBytes(n), randomBytes(n), randomBytes(n));
}

export function signInternal(
  name: ParameterName,
  message: Uint8Array,
  secretKey: Uint8Array,
  optRand?: Uint8Array,
): Uint8Array {
  const p = getParameters(name);
  assertBytes(message, 'message');
  assertBytes(secretKey, 'secretKey', p.secretKeyBytes);
  const pkSeed = secretKey.subarray(2 * p.n, 3 * p.n);
  const randomness = optRand === undefined ? pkSeed : optRand;
  assertBytes(randomness, 'optRand', p.n);
  return signInternalCore(NODE_PRIMITIVES, p, message, secretKey, randomness);
}

export function sign(
  name: ParameterName,
  message: Uint8Array,
  secretKey: Uint8Array,
  options: SignOptions = {},
): Uint8Array {
  const p = getParameters(name);
  assertBytes(message, 'message');
  assertBytes(secretKey, 'secretKey', p.secretKeyBytes);
  const context = options.context === undefined ? EMPTY : options.context;
  assertBytes(context, 'context');
  if (context.length > 255) {
    throw new RangeError('context must contain at most 255 bytes');
  }
  const randomness =
    options.randomness === 'deterministic'
      ? secretKey.subarray(2 * p.n, 3 * p.n)
      : options.randomness === undefined
        ? randomBytes(p.n)
        : options.randomness;
  assertBytes(randomness, 'randomness', p.n);
  const sig = signCore(NODE_PRIMITIVES, p, message, context, secretKey, randomness);
  if (sig === null) {
    throw new RangeError('context must contain at most 255 bytes');
  }
  return sig;
}

export function verifyInternal(
  name: ParameterName,
  message: Uint8Array,
  signature: Uint8Array,
  publicKey: Uint8Array,
): boolean {
  const p = getParameters(name);
  if (
    !(message instanceof Uint8Array) ||
    !(signature instanceof Uint8Array) ||
    !(publicKey instanceof Uint8Array) ||
    publicKey.length !== p.publicKeyBytes
  ) {
    return false;
  }
  return verifyInternalCore(NODE_PRIMITIVES, p, message, signature, publicKey);
}

export function verify(
  name: ParameterName,
  message: Uint8Array,
  signature: Uint8Array,
  publicKey: Uint8Array,
  context: Uint8Array = EMPTY,
): boolean {
  const p = getParameters(name);
  if (
    !(message instanceof Uint8Array) ||
    !(signature instanceof Uint8Array) ||
    !(publicKey instanceof Uint8Array) ||
    !(context instanceof Uint8Array) ||
    publicKey.length !== p.publicKeyBytes
  ) {
    return false;
  }
  return verifyCore(NODE_PRIMITIVES, p, message, signature, context, publicKey);
}
