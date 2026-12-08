#!/usr/bin/env node
/** Differential check: runs Lean CoreJS + PublicJS/Wasm interpreters vs. live Node/V8 on dist/*.js. */
import { execFileSync } from 'node:child_process';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import * as Params from '../dist/params.js';
import * as Prims from '../dist/primitives.js';
import * as Core from '../dist/core.js';
import * as Pub from '../dist/index.js';
import { SLH_DSA_WASM_BYTES } from '../dist/slh-dsa-wasm-bytes.js';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const BIN = path.join(__dirname, '.lake/build/bin/diff_runner');

function mkBytes(n, seed) {
  const out = new Uint8Array(n);
  for (let i = 0; i < n; i++) out[i] = (i * 37 + seed) % 256;
  return out;
}
function catchErr(fn) {
  try {
    return String(fn());
  } catch (e) {
    return e.name + ':' + e.message;
  }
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

// PublicJS + decoded-Wasm differential vectors (dist/index.js + live WebAssembly.Instance)
const wasmMod = new WebAssembly.Module(SLH_DSA_WASM_BYTES);
const wasmInst = new WebAssembly.Instance(wasmMod);
const wex = wasmInst.exports;
const wmem = new Uint8Array(wex.memory.buffer);
const fnExports = WebAssembly.Module.exports(wasmMod).filter((e) => e.kind === 'function');
expected.push('pub:wasm:funcs=42,exports=' + fnExports.length + ',mem=' + wmem.length);

for (const pname of [
  'SLH-DSA-SHA2-128s','SLH-DSA-SHA2-128f','SLH-DSA-SHA2-192s','SLH-DSA-SHA2-192f',
  'SLH-DSA-SHA2-256s','SLH-DSA-SHA2-256f','SLH-DSA-SHAKE-128s','SLH-DSA-SHAKE-128f',
  'SLH-DSA-SHAKE-192s','SLH-DSA-SHAKE-192f','SLH-DSA-SHAKE-256s','SLH-DSA-SHAKE-256f',
]) {
  const p = Pub.getParameters(pname);
  expected.push('pub:param:' + pname + '=' + [p.n,p.h,p.d,p.hp,p.secretKeyBytes,p.publicKeyBytes,p.signatureBytes].join(','));
}
expected.push('pub:getParameters:unknown=' + catchErr(() => Pub.getParameters('SLH-DSA-UNKNOWN')));

const msgShort = mkBytes(37, 55), ctxSample = mkBytes(19, 66);
const skDummy = mkBytes(64, 12), pkDummy = mkBytes(32, 13), sigDummy = mkBytes(17088, 14);
expected.push('pub:keygenInternal:badSeed=' + catchErr(() => Pub.keygenInternal('SLH-DSA-SHA2-128f', mkBytes(15, 1), mkBytes(16, 2), mkBytes(16, 3))));
expected.push('pub:sign:badCtx=' + catchErr(() => Pub.sign('SLH-DSA-SHA2-128f', msgShort, skDummy, { context: mkBytes(256, 1) })));
expected.push('pub:sign:badSk=' + catchErr(() => Pub.sign('SLH-DSA-SHA2-128f', msgShort, mkBytes(32, 1), {})));
expected.push('pub:sign:badType=' + catchErr(() => Pub.sign('SLH-DSA-SHA2-128f', 42, skDummy, {})));
expected.push('pub:verifyInternal:badLen=' + Pub.verifyInternal('SLH-DSA-SHA2-128f', msgShort, mkBytes(100, 1), pkDummy));
expected.push('pub:verify:badCtx=' + Pub.verify('SLH-DSA-SHA2-128f', msgShort, sigDummy, pkDummy, mkBytes(256, 1)));
expected.push('pub:verify:badType=' + Pub.verify('SLH-DSA-SHA2-128f', 42, sigDummy, pkDummy, ctxSample));

const IO_CHUNK = 65536, IO_SK = 196608, IO_RAND = 196800, IO_CTX = 196864;
const ADDR_SLH_R = 17536, ADDR_SLH_DIGEST = 17568;
const chunk1 = mkBytes(200, 88), chunk2 = mkBytes(150, 99);
const fullMsg = new Uint8Array(chunk1.length + chunk2.length);
fullMsg.set(chunk1, 0);
fullMsg.set(chunk2, chunk1.length);

for (const [label, pid, n, mLen, useCtx] of [
  ['sha2-128f-raw', 1, 16, 34, 0],
  ['sha2-128f-ctx', 1, 16, 34, 1],
  ['sha2-256f-ctx', 5, 32, 49, 1],
  ['shake-128f-ctx', 7, 16, 34, 1],
]) {
  const sk = mkBytes(4 * n, 20 + pid);
  const rand = mkBytes(n, 40 + pid);
  const ctx = useCtx === 1 ? ctxSample : new Uint8Array(0);
  wmem.set(sk, IO_SK);
  wmem.set(rand, IO_RAND);
  wmem.set(ctx, IO_CTX);
  wex.slh_prfmsg_init(pid, IO_SK, IO_RAND, IO_CTX, ctx.length, useCtx);
  wmem.set(chunk1, IO_CHUNK);
  wex.slh_stream_update(pid, IO_CHUNK, chunk1.length);
  wmem.set(chunk2, IO_CHUNK);
  wex.slh_stream_update(pid, IO_CHUNK, chunk2.length);
  wex.slh_prfmsg_final(pid);
  const rBytes = wmem.slice(ADDR_SLH_R, ADDR_SLH_R + n);

  wex.slh_hmsg_init(pid, 0, IO_SK, IO_CTX, ctx.length, useCtx, 1);
  wmem.set(fullMsg, IO_CHUNK);
  wex.slh_stream_update(pid, IO_CHUNK, fullMsg.length);
  wex.slh_hmsg_final(pid);
  const digBytes = wmem.slice(ADDR_SLH_DIGEST, ADDR_SLH_DIGEST + mLen);

  wex.slh_zero_scratch();
  const rWiped = wmem.slice(ADDR_SLH_R, ADDR_SLH_R + n).every((b) => b === 0);
  const digWiped = wmem.slice(ADDR_SLH_DIGEST, ADDR_SLH_DIGEST + mLen).every((b) => b === 0);

  expected.push('pub:stream:' + label + ':R=' + hex(rBytes));
  expected.push('pub:stream:' + label + ':Hmsg=' + hex(digBytes));
  expected.push('pub:stream:' + label + ':wiped=' + (rWiped && digWiped));
}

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
console.log('CoreJS + PublicJS/Wasm vs. Node/V8 differential check passed (' + expected.length + '/' + expected.length + ' vectors match byte-for-byte).');
