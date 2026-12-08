import assert from 'node:assert/strict';
import { test } from 'node:test';
import {
  getParameters,
  keygenInternal,
  sign,
  signInternal,
  verify,
  verifyInternal,
} from '../src/index.js';
import type { ParameterName } from '../src/index.js';
import { bytes, concat, equalBytes, mutate } from './helpers.js';

const STREAM_SETS: readonly ParameterName[] = [
  'SLH-DSA-SHA2-128f',
  'SLH-DSA-SHA2-256f',
  'SLH-DSA-SHAKE-128f',
  'SLH-DSA-SHAKE-256f',
];

const CHUNK_BOUNDARY_LENGTHS = [
  0,
  65535,
  65536,
  65537,
  131071,
  131072,
  131073,
  200000,
  1048576,
];

for (const name of STREAM_SETS) {
  const p = getParameters(name);
  const kp = keygenInternal(name, bytes(p.n, 11), bytes(p.n, 22), bytes(p.n, 33));

  test(`${name}: multi-chunk streaming across 64 KiB boundaries up to 1 MiB`, () => {
    const ctx = bytes(29, 71);
    const rand = bytes(p.n, 83);
    for (const len of CHUNK_BOUNDARY_LENGTHS) {
      const msg = bytes(len, (len % 251) + 1);
      const sig = sign(name, msg, kp.secretKey, { context: ctx, randomness: rand });
      assert.equal(sig.length, p.signatureBytes);
      assert.equal(verify(name, msg, sig, kp.publicKey, ctx), true, `verify len=${len}`);
      assert.equal(verify(name, msg, sig, kp.publicKey, bytes(29, 72)), false, `wrong ctx len=${len}`);

      // Verify streaming internal matches streaming external domain framing
      const framed = concat(bytes(1, 0), bytes(1, ctx.length), ctx, msg);
      const sigInt = signInternal(name, framed, kp.secretKey, rand);
      equalBytes(sig, sigInt, `external/internal match len=${len}`);
      assert.equal(verifyInternal(name, framed, sigInt, kp.publicKey), true, `verifyInternal len=${len}`);
    }
  });

  test(`${name}: 1 MiB message tampering detected at start, chunk boundary, middle, and end`, () => {
    const msg = bytes(1048576, 47);
    const sig = sign(name, msg, kp.secretKey, { randomness: 'deterministic' });
    assert.equal(verify(name, msg, sig, kp.publicKey), true);
    for (const pos of [0, 65535, 65536, 524288, 1048575]) {
      assert.equal(verify(name, mutate(msg, pos), sig, kp.publicKey), false, `tamper at ${pos}`);
    }
  });
}

test('persistent Wasm memory hygiene across consecutive calls and thrown errors', () => {
  const kpA = keygenInternal('SLH-DSA-SHA2-128f', bytes(16, 1), bytes(16, 2), bytes(16, 3));
  const kpB = keygenInternal('SLH-DSA-SHAKE-256f', bytes(32, 4), bytes(32, 5), bytes(32, 6));
  const msg = bytes(140000, 9);

  // Trigger error paths between valid operations to ensure try/finally leaves clean state
  assert.throws(() => sign('SLH-DSA-SHA2-128f', msg, kpA.secretKey, { context: bytes(256, 1) }), RangeError);
  assert.throws(() => sign('SLH-DSA-SHA2-128f', 'not-bytes' as unknown as Uint8Array, kpA.secretKey), TypeError);
  assert.throws(() => getParameters('SLH-DSA-INVALID' as ParameterName), RangeError);

  const sigA1 = sign('SLH-DSA-SHA2-128f', msg, kpA.secretKey, { randomness: 'deterministic' });
  const sigB = sign('SLH-DSA-SHAKE-256f', msg, kpB.secretKey, { randomness: 'deterministic' });
  const sigA2 = sign('SLH-DSA-SHA2-128f', msg, kpA.secretKey, { randomness: 'deterministic' });

  equalBytes(sigA1, sigA2, 'interleaved SHAKE-256f call does not perturb deterministic SHA2-128f signature');
  assert.equal(verify('SLH-DSA-SHA2-128f', msg, sigA1, kpA.publicKey), true);
  assert.equal(verify('SLH-DSA-SHAKE-256f', msg, sigB, kpB.publicKey), true);
  assert.equal(verify('SLH-DSA-SHA2-128f', msg, sigB, kpA.publicKey), false);
});
