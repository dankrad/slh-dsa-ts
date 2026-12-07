#!/usr/bin/env node
/** Differential check: runs Lean CoreJS interpreter on distProgram vs. live Node/V8 on dist/*.js. */
import { execFileSync } from 'node:child_process';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import * as Params from '../dist/params.js';
import * as Prims from '../dist/primitives.js';
import * as Core from '../dist/core.js';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const BIN = path.join(__dirname, '.lake/build/bin/diff_runner');

function mkBytes(n, seed) {
  const out = new Uint8Array(n);
  for (let i = 0; i < n; i++) out[i] = (i * 37 + seed) % 256;
  return out;
}
const hex = (b) => Buffer.from(b).toString('hex');

const expected = [];
for (const pname of [
  'SLH_DSA_SHA2_128S','SLH_DSA_SHA2_128F','SLH_DSA_SHA2_192S','SLH_DSA_SHA2_192F',
  'SLH_DSA_SHA2_256S','SLH_DSA_SHA2_256F','SLH_DSA_SHAKE_128S','SLH_DSA_SHAKE_128F',
  'SLH_DSA_SHAKE_192S','SLH_DSA_SHAKE_192F','SLH_DSA_SHAKE_256S','SLH_DSA_SHAKE_256F',
]) {
  const p = Params[pname];
  expected.push('param:' + pname + '=' + [p.n,p.h,p.d,p.hp,p.len1,p.len2,p.len,p.mdBytes,p.treeBytes,p.leafBytes,p.signatureBytes].join(','));
}
for (const len of [0, 55, 56, 64, 111, 112, 135, 136]) {
  const msg = mkBytes(len, 11);
  expected.push('sha256:' + len + '=' + hex(Prims.sha256Core(msg)));
  expected.push('sha512:' + len + '=' + hex(Prims.sha512Core(msg)));
}
for (const len of [0, 1, 135, 136, 137]) {
  const msg = mkBytes(len, 11);
  expected.push('shake256:' + len + '=' + hex(Prims.shake256Core(msg, 48)));
}
for (const klen of [0, 64, 65, 128, 129]) {
  const key = mkBytes(klen, 23), msg = mkBytes(32, 41);
  expected.push('hmac256:' + klen + '=' + hex(Prims.hmacSha256Core(key, msg)));
  expected.push('hmac512:' + klen + '=' + hex(Prims.hmacSha512Core(key, msg)));
}
const bA = mkBytes(32, 7), bB = mkBytes(32, 7), bC = mkBytes(32, 8), bD = mkBytes(31, 7);
expected.push('eq:same=' + Prims.bytesEqualCore(bA, bB));
expected.push('eq:diff=' + Prims.bytesEqualCore(bA, bC));
expected.push('eq:len=' + Prims.bytesEqualCore(bA, bD));

const sk16 = mkBytes(16, 1), prf16 = mkBytes(16, 2), pk16 = mkBytes(16, 3), msg16 = mkBytes(16, 4);
const sk32 = mkBytes(32, 5), pk32 = mkBytes(32, 6), msg32 = mkBytes(32, 7);
const adrs0 = Core.zeroAdrs();
const adrs1 = Core.withLayerTree(3, 0x123456789abcn);
expected.push('toByteBig=' + hex(Core.toByteBig(0x123456789abcdef0n, 12)));
expected.push('toInt=' + Core.toInt(mkBytes(8, 19)) + 'n');
expected.push('base2b=[' + Core.base2b(msg16, 6, 10).join(',') + ']');
expected.push('wotsDigits:128f=[' + Core.wotsDigits(Params.SLH_DSA_SHA2_128F, msg16).join(',') + ']');
expected.push('encodeAdrs=' + hex(Core.encodeAdrs(adrs1)));
expected.push('encodeAdrsC=' + hex(Core.encodeAdrsCompressed(adrs1)));
expected.push('hashF:sha2=' + hex(Core.hashF(Prims.VERIFIED_PRIMITIVES, Params.SLH_DSA_SHA2_128F, pk16, adrs1, msg16)));
expected.push('hashF:shake=' + hex(Core.hashF(Prims.VERIFIED_PRIMITIVES, Params.SLH_DSA_SHAKE_128F, pk16, adrs1, msg16)));
expected.push('hashH:sha256f=' + hex(Core.hashH(Prims.VERIFIED_PRIMITIVES, Params.SLH_DSA_SHA2_256F, pk32, adrs1, mkBytes(64, 9))));
expected.push('hashT:sha2=' + hex(Core.hashT(Prims.VERIFIED_PRIMITIVES, Params.SLH_DSA_SHA2_128F, pk16, adrs1, mkBytes(64, 13))));
expected.push('hashPRF:sha2=' + hex(Core.hashPRF(Prims.VERIFIED_PRIMITIVES, Params.SLH_DSA_SHA2_128F, pk16, sk16, adrs1)));
expected.push('hashPRFmsg:sha2=' + hex(Core.hashPRFmsg(Prims.VERIFIED_PRIMITIVES, Params.SLH_DSA_SHA2_128F, prf16, pk16, msg32)));
expected.push('hashHmsg:sha2=' + hex(Core.hashHmsg(Prims.VERIFIED_PRIMITIVES, Params.SLH_DSA_SHA2_128F, sk16, pk16, prf16, msg32)));
expected.push('hashHmsg:shake=' + hex(Core.hashHmsg(Prims.VERIFIED_PRIMITIVES, Params.SLH_DSA_SHAKE_128F, sk16, pk16, prf16, msg32)));
expected.push('hashHmsg:sha256f=' + hex(Core.hashHmsg(Prims.VERIFIED_PRIMITIVES, Params.SLH_DSA_SHA2_256F, sk32, pk32, msg32, msg32)));
expected.push('chain:sha2=' + hex(Core.chain(Prims.VERIFIED_PRIMITIVES, Params.SLH_DSA_SHA2_128F, msg16, 2, 5, pk16, adrs0)));
expected.push('chain:shake=' + hex(Core.chain(Prims.VERIFIED_PRIMITIVES, Params.SLH_DSA_SHAKE_128F, msg16, 1, 3, pk16, adrs0)));
expected.push('forsNode:sha2=' + hex(Core.forsNode(Prims.VERIFIED_PRIMITIVES, Params.SLH_DSA_SHA2_128F, sk16, 3, 2, pk16, adrs0)));
expected.push('climb:sha2=' + hex(Core.climb(Prims.VERIFIED_PRIMITIVES, Params.SLH_DSA_SHA2_128F, msg16, 5, 5, mkBytes(32, 31), 2, pk16, adrs0)));
expected.push('signCore:badCtx=' + String(Core.signCore(Prims.VERIFIED_PRIMITIVES, Params.SLH_DSA_SHA2_128F, msg16, mkBytes(256, 1), mkBytes(64, 2), pk16)));
expected.push('verifyCore:badCtx=' + Core.verifyCore(Prims.VERIFIED_PRIMITIVES, Params.SLH_DSA_SHA2_128F, msg16, msg16, mkBytes(256, 1), mkBytes(32, 2)));
expected.push('verifyInternal:badLen=' + Core.verifyInternalCore(Prims.VERIFIED_PRIMITIVES, Params.SLH_DSA_SHA2_128F, msg16, msg16, mkBytes(32, 2)));

const actual = execFileSync(BIN, [], { encoding: 'utf8' }).trim().split('\n');
if (actual.length !== expected.length) {
  console.error('Line count mismatch: Lean=' + actual.length + ' Node=' + expected.length);
  process.exit(1);
}
for (let i = 0; i < expected.length; i++) {
  if (actual[i] !== expected[i]) {
    console.error('MISMATCH at ' + i + '\n  Lean: ' + actual[i] + '\n  Node: ' + expected[i]);
    process.exit(1);
  }
}
console.log('CoreJS vs. Node/V8 differential check passed (' + expected.length + '/' + expected.length + ' vectors match byte-for-byte).');

