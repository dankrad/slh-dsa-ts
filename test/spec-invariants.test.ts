/** White-box checks derived from FIPS 205 and the pinned Lean spec. */
import assert from 'node:assert/strict';
import { createHash, createHmac, timingSafeEqual } from 'node:crypto';
import { test } from 'node:test';
import { PARAMETER_NAMES, PARAMETERS, sign, verify } from '../src/index.js';
import {
  base2b,
  digestLeaf,
  digestTree,
  encodeAdrs,
  encodeAdrsCompressed,
  FORS_ROOTS,
  FORS_TREE,
  forsNode,
  forsPkFromSig,
  forsSign,
  hashF,
  hashT,
  setTypeAndClear,
  withContext,
  withKeypair,
  withLayerTree,
  withWord2,
  withWord3,
  WOTS_HASH,
  wotsDigits,
  wotsPkFromSig,
  wotsPkGen,
  wotsSign,
} from '../src/core.js';
import type { Primitives } from '../src/core.js';

const hex = (bytes: Uint8Array): string => Buffer.from(bytes).toString('hex');

const PRIM: Primitives = {
  sha256: data => createHash('sha256').update(data).digest(),
  sha512: data => createHash('sha512').update(data).digest(),
  shake256: (data, outLen) => createHash('shake256', { outputLength: outLen }).update(data).digest(),
  hmacSha256: (key, data) => createHmac('sha256', key).update(data).digest(),
  hmacSha512: (key, data) => createHmac('sha512', key).update(data).digest(),
  bytesEqual: (a, b) => a.length === b.length && timingSafeEqual(a, b),
};

test('spec invariants: 4 exact full/compressed address and clearing assertions', () => {
  const a = withWord3(
    withWord2(withKeypair(setTypeAndClear(withLayerTree(0x12, 0xfedcba9876543210n), 6), 0x12345678), 0x90abcdef),
    0xdeadbeef,
  );
  assert.equal(hex(encodeAdrs(a)), '0000001200000000fedcba9876543210000000061234567890abcdefdeadbeef');
  assert.equal(hex(encodeAdrsCompressed(a)), '12fedcba9876543210061234567890abcdefdeadbeef');
  const cleared = withKeypair(setTypeAndClear(a, 1), 2);
  assert.equal(hex(encodeAdrs(cleared)), '0000001200000000fedcba987654321000000001000000020000000000000000');
  assert.equal(hex(encodeAdrsCompressed(cleared)), '12fedcba987654321001000000020000000000000000');
});

test('spec invariants: 840 base2b assertions against an independent bitstring oracle', () => {
  let seed = 0x12345678;
  const next = () => {
    seed ^= seed << 13; seed ^= seed >>> 17; seed ^= seed << 5;
    return seed >>> 0;
  };
  for (let b = 1; b <= 14; b++) for (let count = 1; count <= 60; count++) {
    const bytes = Uint8Array.from({ length: Math.ceil(b * count / 8) }, () => next() & 255);
    const bits = [...bytes].map(x => x.toString(2).padStart(8, '0')).join('');
    const expected = Array.from({ length: count }, (_, i) => parseInt(bits.slice(i * b, (i + 1) * b), 2));
    assert.deepEqual(base2b(bytes, b, count), expected, `b=${b}, count=${count}`);
  }
});

test('spec invariants: 108 all-set digest, checksum, hash and context rejection assertions', () => {
  for (const name of PARAMETER_NAMES) {
    const p = PARAMETERS[name];
    const fullDigest = new Uint8Array(p.m).fill(255);
    assert.equal(digestTree(p, fullDigest), (1n << BigInt(p.h - p.hp)) - 1n, `${name}: tree mask`);
    assert.equal(digestLeaf(p, fullDigest), 2 ** p.hp - 1, `${name}: leaf mask`);

    for (const fill of [0, 255, 0x5a]) {
      const message = new Uint8Array(p.n).fill(fill);
      const digits = [...message].flatMap(x => [x >> 4, x & 15]);
      const checksum = digits.reduce((sum, x) => sum + 15 - x, 0);
      assert.deepEqual(wotsDigits(p, message), [
        ...digits, (checksum >> 8) & 15, (checksum >> 4) & 15, checksum & 15,
      ], `${name}: checksum fill=${fill}`);
    }

    assert.throws(() => sign(name, new Uint8Array(), new Uint8Array(p.secretKeyBytes), {
      context: new Uint8Array(256),
    }), RangeError, `${name}: reject signing context 256`);
    assert.equal(verify(name, new Uint8Array(), new Uint8Array(p.signatureBytes),
      new Uint8Array(p.publicKeyBytes), new Uint8Array(256)), false, `${name}: reject verification context 256`);

    const seed = Uint8Array.from({ length: p.n }, (_, i) => i + 9);
    const address = withWord3(withWord2(withKeypair(setTypeAndClear(withLayerTree(13, 0xfedcba9876543210n), 3), 511), 14), 360447);
    const short = new Uint8Array(p.n).fill(0xa7);
    const long = new Uint8Array(p.n * 2).fill(0x3c);
    const digest = (algorithm: string, ...parts: Uint8Array[]) => {
      const h = createHash(algorithm, p.family === 'SHAKE' ? { outputLength: p.n } : undefined);
      for (const part of parts) h.update(part);
      return h.digest().subarray(0, p.n);
    };
    assert.equal(hex(hashF(PRIM, p, seed, address, short)), p.family === 'SHAKE'
      ? hex(digest('shake256', seed, encodeAdrs(address), short))
      : hex(digest('sha256', seed, new Uint8Array(64 - p.n), encodeAdrsCompressed(address), short)), `${name}: F/PRF`);
    assert.equal(hex(hashT(PRIM, p, seed, address, long)), p.family === 'SHAKE'
      ? hex(digest('shake256', seed, encodeAdrs(address), long))
      : hex(digest(p.n === 16 ? 'sha256' : 'sha512', seed,
        new Uint8Array((p.n === 16 ? 64 : 128) - p.n), encodeAdrsCompressed(address), long)), `${name}: H/T`);
  }
});

test('spec invariants: 3 exact empty, one-byte and 255-byte context framing assertions', () => {
  for (const length of [0, 1, 255]) {
    const context = new Uint8Array(length).fill(7), message = Uint8Array.of(255, 0);
    assert.equal(hex(withContext(message, context)),
      hex(Uint8Array.from([0, length, ...context, ...message])));
  }
});

test('spec invariants: 72 WOTS reconstruction and reduced-height FORS root assertions', () => {
  for (const name of PARAMETER_NAMES) {
    const p = PARAMETERS[name];
    const secret = Uint8Array.from({ length: p.n }, (_, i) => (i * 37 + 9) & 255);
    const seed = new Uint8Array(p.n).fill(0x43);
    const address = withKeypair(setTypeAndClear(withLayerTree(16, 0xffffffffffffffffn), WOTS_HASH), 511);
    const publicKey = wotsPkGen(PRIM, p, secret, seed, address);
    for (const fill of [0, 255, 90]) {
      const message = new Uint8Array(p.n).fill(fill);
      const signature = wotsSign(PRIM, p, message, secret, seed, address);
      assert.equal(hex(wotsPkFromSig(PRIM, p, signature, message, seed, address)), hex(publicKey),
        `${name}: WOTS fill=${fill}`);
    }

    const reduced = { ...p, a: 3, k: 3, mdBytes: 2, forsSignatureBytes: 3 * 4 * p.n };
    const forsAddress = withKeypair(setTypeAndClear(withLayerTree(0, 0xffffffffffffffffn), FORS_TREE), 511);
    const roots = Array.from({ length: reduced.k }, (_, i) =>
      forsNode(PRIM, reduced, secret, i, reduced.a, seed, forsAddress));
    const rootsAdrs = withKeypair(setTypeAndClear(forsAddress, FORS_ROOTS), 511);
    const expected = hashT(PRIM, reduced, seed, rootsAdrs, Buffer.concat(roots));
    for (const md of [Uint8Array.of(255, 255), Uint8Array.of(0, 0), Uint8Array.of(0xe7, 0x80)]) {
      const signature = forsSign(PRIM, reduced, md, secret, seed, forsAddress);
      assert.equal(hex(forsPkFromSig(PRIM, reduced, signature, md, seed, forsAddress)), hex(expected),
        `${name}: reduced FORS digest=${hex(md)}`);
    }
  }
});
