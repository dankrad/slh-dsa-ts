/** Pure CoreTS FIPS 205 SLH-DSA core, extracted directly to Lean 4. */

import type { Parameters } from './params.js';
import { bytesFromNumbers, concat, concatNums, sliceBytes, zeroBytes } from './core-runtime.js';

export interface Primitives {
  readonly sha256: (data: Uint8Array) => Uint8Array;
  readonly sha512: (data: Uint8Array) => Uint8Array;
  readonly shake256: (data: Uint8Array, outLen: number) => Uint8Array;
  readonly hmacSha256: (key: Uint8Array, data: Uint8Array) => Uint8Array;
  readonly hmacSha512: (key: Uint8Array, data: Uint8Array) => Uint8Array;
  readonly bytesEqual: (a: Uint8Array, b: Uint8Array) => boolean;
}

export interface Adrs {
  readonly layer: number;
  readonly tree: bigint;
  readonly typ: number;
  readonly keypair: number;
  readonly word2: number;
  readonly word3: number;
}

export interface CoreKeyPair {
  readonly secretKey: Uint8Array;
  readonly publicKey: Uint8Array;
}

export const WOTS_HASH: number = 0;
export const WOTS_PK: number = 1;
export const TREE: number = 2;
export const FORS_TREE: number = 3;
export const FORS_ROOTS: number = 4;
export const WOTS_PRF: number = 5;
export const FORS_PRF: number = 6;

export function toByteBig(value: bigint, len: number): Uint8Array {
  const out: number[] = [];
  for (let i = 0; i < len; i++) {
    const shift = BigInt((len - 1 - i) * 8);
    out.push(Number((value >> shift) & 255n));
  }
  return bytesFromNumbers(out);
}

export function toByte(value: number, len: number): Uint8Array {
  return toByteBig(BigInt(value), len);
}

export function toInt(bytes: Uint8Array): bigint {
  let value = 0n;
  for (let i = 0; i < bytes.length; i++) {
    value = (value << 8n) | BigInt(bytes[i]);
  }
  return value;
}

export function base2b(bytes: Uint8Array, b: number, count: number): number[] {
  const digits: number[] = [];
  let inp = 0;
  let bits = 0;
  let total = 0;
  const mask = (1 << b) - 1;
  for (let i = 0; i < count; i++) {
    while (bits < b) {
      total = (total << 8) + bytes[inp];
      inp = inp + 1;
      bits = bits + 8;
    }
    bits = bits - b;
    digits.push((total >>> bits) & mask);
    total = total & ((1 << bits) - 1);
  }
  return digits;
}

export function block(p: Parameters, bytes: Uint8Array, index: number): Uint8Array {
  const start = index * p.n;
  return sliceBytes(bytes, start, start + p.n);
}

export function zeroAdrs(): Adrs {
  return { layer: 0, tree: 0n, typ: 0, keypair: 0, word2: 0, word3: 0 };
}

export function setTypeAndClear(adrs: Adrs, typ: number): Adrs {
  return {
    layer: adrs.layer,
    tree: adrs.tree,
    typ,
    keypair: 0,
    word2: 0,
    word3: 0,
  };
}

export function withLayerTree(layer: number, tree: bigint): Adrs {
  return { layer, tree, typ: 0, keypair: 0, word2: 0, word3: 0 };
}

export function withKeypair(adrs: Adrs, keypair: number): Adrs {
  return {
    layer: adrs.layer,
    tree: adrs.tree,
    typ: adrs.typ,
    keypair,
    word2: adrs.word2,
    word3: adrs.word3,
  };
}

export function withWord2(adrs: Adrs, word2: number): Adrs {
  return {
    layer: adrs.layer,
    tree: adrs.tree,
    typ: adrs.typ,
    keypair: adrs.keypair,
    word2,
    word3: adrs.word3,
  };
}

export function withWord3(adrs: Adrs, word3: number): Adrs {
  return {
    layer: adrs.layer,
    tree: adrs.tree,
    typ: adrs.typ,
    keypair: adrs.keypair,
    word2: adrs.word2,
    word3,
  };
}

export function encodeAdrs(adrs: Adrs): Uint8Array {
  return concat([
    toByte(adrs.layer, 4),
    toByteBig(adrs.tree, 12),
    toByte(adrs.typ, 4),
    toByte(adrs.keypair, 4),
    toByte(adrs.word2, 4),
    toByte(adrs.word3, 4),
  ]);
}

export function encodeAdrsCompressed(adrs: Adrs): Uint8Array {
  return concat([
    toByte(adrs.layer, 1),
    toByteBig(adrs.tree, 8),
    toByte(adrs.typ, 1),
    toByte(adrs.keypair, 4),
    toByte(adrs.word2, 4),
    toByte(adrs.word3, 4),
  ]);
}

export function hashF(
  prim: Primitives,
  p: Parameters,
  pkSeed: Uint8Array,
  adrs: Adrs,
  msg: Uint8Array,
): Uint8Array {
  if (p.family === 'SHAKE') {
    return prim.shake256(concat([pkSeed, encodeAdrs(adrs), msg]), p.n);
  }
  const full = prim.sha256(concat([pkSeed, zeroBytes(64 - p.n), encodeAdrsCompressed(adrs), msg]));
  return sliceBytes(full, 0, p.n);
}

export function hashPRF(
  prim: Primitives,
  p: Parameters,
  pkSeed: Uint8Array,
  skSeed: Uint8Array,
  adrs: Adrs,
): Uint8Array {
  if (p.family === 'SHAKE') {
    return prim.shake256(concat([pkSeed, encodeAdrs(adrs), skSeed]), p.n);
  }
  const full = prim.sha256(concat([pkSeed, zeroBytes(64 - p.n), encodeAdrsCompressed(adrs), skSeed]));
  return sliceBytes(full, 0, p.n);
}

export function hashH(
  prim: Primitives,
  p: Parameters,
  pkSeed: Uint8Array,
  adrs: Adrs,
  msg: Uint8Array,
): Uint8Array {
  if (p.family === 'SHAKE') {
    return prim.shake256(concat([pkSeed, encodeAdrs(adrs), msg]), p.n);
  }
  if (p.n === 16) {
    const full = prim.sha256(concat([pkSeed, zeroBytes(64 - p.n), encodeAdrsCompressed(adrs), msg]));
    return sliceBytes(full, 0, p.n);
  }
  const full = prim.sha512(concat([pkSeed, zeroBytes(128 - p.n), encodeAdrsCompressed(adrs), msg]));
  return sliceBytes(full, 0, p.n);
}

export function hashT(
  prim: Primitives,
  p: Parameters,
  pkSeed: Uint8Array,
  adrs: Adrs,
  msg: Uint8Array,
): Uint8Array {
  if (p.family === 'SHAKE') {
    return prim.shake256(concat([pkSeed, encodeAdrs(adrs), msg]), p.n);
  }
  if (p.n === 16) {
    const full = prim.sha256(concat([pkSeed, zeroBytes(64 - p.n), encodeAdrsCompressed(adrs), msg]));
    return sliceBytes(full, 0, p.n);
  }
  const full = prim.sha512(concat([pkSeed, zeroBytes(128 - p.n), encodeAdrsCompressed(adrs), msg]));
  return sliceBytes(full, 0, p.n);
}

export function hashPRFmsg(
  prim: Primitives,
  p: Parameters,
  skPrf: Uint8Array,
  optRand: Uint8Array,
  msg: Uint8Array,
): Uint8Array {
  if (p.family === 'SHAKE') {
    return prim.shake256(concat([skPrf, optRand, msg]), p.n);
  }
  if (p.n === 16) {
    const full = prim.hmacSha256(skPrf, concat([optRand, msg]));
    return sliceBytes(full, 0, p.n);
  }
  const full = prim.hmacSha512(skPrf, concat([optRand, msg]));
  return sliceBytes(full, 0, p.n);
}

export function mgf1Sha256(prim: Primitives, seed: Uint8Array, outLen: number): Uint8Array {
  const blocks = Math.floor((outLen + 31) / 32);
  const chunks: Uint8Array[] = [];
  for (let c = 0; c < blocks; c++) {
    chunks.push(prim.sha256(concat([seed, toByte(c, 4)])));
  }
  return sliceBytes(concat(chunks), 0, outLen);
}

export function mgf1Sha512(prim: Primitives, seed: Uint8Array, outLen: number): Uint8Array {
  const blocks = Math.floor((outLen + 63) / 64);
  const chunks: Uint8Array[] = [];
  for (let c = 0; c < blocks; c++) {
    chunks.push(prim.sha512(concat([seed, toByte(c, 4)])));
  }
  return sliceBytes(concat(chunks), 0, outLen);
}

export function hashHmsg(
  prim: Primitives,
  p: Parameters,
  r: Uint8Array,
  pkSeed: Uint8Array,
  pkRoot: Uint8Array,
  msg: Uint8Array,
): Uint8Array {
  if (p.family === 'SHAKE') {
    return prim.shake256(concat([r, pkSeed, pkRoot, msg]), p.m);
  }
  if (p.n === 16) {
    const inner = prim.sha256(concat([r, pkSeed, pkRoot, msg]));
    return mgf1Sha256(prim, concat([r, pkSeed, inner]), p.m);
  }
  const inner = prim.sha512(concat([r, pkSeed, pkRoot, msg]));
  return mgf1Sha512(prim, concat([r, pkSeed, inner]), p.m);
}

export function chain(
  prim: Primitives,
  p: Parameters,
  x: Uint8Array,
  start: number,
  steps: number,
  pkSeed: Uint8Array,
  adrs: Adrs,
): Uint8Array {
  let tmp = x;
  for (let j = 0; j < steps; j++) {
    tmp = hashF(prim, p, pkSeed, withWord3(adrs, start + j), tmp);
  }
  return tmp;
}

export function wotsDigits(p: Parameters, msg: Uint8Array): number[] {
  const digits = base2b(msg, p.lgw, p.len1);
  let csum = 0;
  for (let i = 0; i < p.len1; i++) {
    csum = csum + (p.w - 1 - digits[i]);
  }
  const shift = (8 - ((p.len2 * p.lgw) % 8)) % 8;
  const shifted = csum << shift;
  const csumLen = Math.floor((p.len2 * p.lgw + 7) / 8);
  const csumDigits = base2b(toByte(shifted, csumLen), p.lgw, p.len2);
  return concatNums(digits, csumDigits);
}

export function wotsSkAdrs(adrs: Adrs): Adrs {
  return withKeypair(setTypeAndClear(adrs, WOTS_PRF), adrs.keypair);
}

export function wotsPkAdrs(adrs: Adrs): Adrs {
  return withKeypair(setTypeAndClear(adrs, WOTS_PK), adrs.keypair);
}

export function wotsPkGen(
  prim: Primitives,
  p: Parameters,
  skSeed: Uint8Array,
  pkSeed: Uint8Array,
  adrs: Adrs,
): Uint8Array {
  const skBase = wotsSkAdrs(adrs);
  const chunks: Uint8Array[] = [];
  for (let i = 0; i < p.len; i++) {
    const sk = hashPRF(prim, p, pkSeed, skSeed, withWord2(skBase, i));
    chunks.push(chain(prim, p, sk, 0, p.w - 1, pkSeed, withWord2(adrs, i)));
  }
  return hashT(prim, p, pkSeed, wotsPkAdrs(adrs), concat(chunks));
}

export function wotsSign(
  prim: Primitives,
  p: Parameters,
  msg: Uint8Array,
  skSeed: Uint8Array,
  pkSeed: Uint8Array,
  adrs: Adrs,
): Uint8Array {
  const digits = wotsDigits(p, msg);
  const skBase = wotsSkAdrs(adrs);
  const chunks: Uint8Array[] = [];
  for (let i = 0; i < p.len; i++) {
    const sk = hashPRF(prim, p, pkSeed, skSeed, withWord2(skBase, i));
    chunks.push(chain(prim, p, sk, 0, digits[i], pkSeed, withWord2(adrs, i)));
  }
  return concat(chunks);
}

export function wotsPkFromSig(
  prim: Primitives,
  p: Parameters,
  sig: Uint8Array,
  msg: Uint8Array,
  pkSeed: Uint8Array,
  adrs: Adrs,
): Uint8Array {
  const digits = wotsDigits(p, msg);
  const chunks: Uint8Array[] = [];
  for (let i = 0; i < p.len; i++) {
    const d = digits[i];
    chunks.push(chain(prim, p, block(p, sig, i), d, p.w - 1 - d, pkSeed, withWord2(adrs, i)));
  }
  return hashT(prim, p, pkSeed, wotsPkAdrs(adrs), concat(chunks));
}

export function xmssNode(
  prim: Primitives,
  p: Parameters,
  skSeed: Uint8Array,
  index: number,
  height: number,
  pkSeed: Uint8Array,
  adrs: Adrs,
): Uint8Array {
  if (height === 0) {
    return wotsPkGen(prim, p, skSeed, pkSeed, withKeypair(setTypeAndClear(adrs, WOTS_HASH), index));
  }
  const lnode = xmssNode(prim, p, skSeed, 2 * index, height - 1, pkSeed, adrs);
  const rnode = xmssNode(prim, p, skSeed, 2 * index + 1, height - 1, pkSeed, adrs);
  const treeAdrs = withWord3(withWord2(setTypeAndClear(adrs, TREE), height), index);
  return hashH(prim, p, pkSeed, treeAdrs, concat([lnode, rnode]));
}

export function climb(
  prim: Primitives,
  p: Parameters,
  startNode: Uint8Array,
  idx: number,
  startTreeIdx: number,
  auth: Uint8Array,
  height: number,
  pkSeed: Uint8Array,
  adrs: Adrs,
): Uint8Array {
  let node = startNode;
  let ti = startTreeIdx;
  for (let j = 0; j < height; j++) {
    const sibling = block(p, auth, j);
    if (((idx >>> j) & 1) === 0) {
      ti = Math.floor(ti / 2);
      const stepAdrs = withWord3(withWord2(adrs, j + 1), ti);
      node = hashH(prim, p, pkSeed, stepAdrs, concat([node, sibling]));
    } else {
      ti = Math.floor((ti - 1) / 2);
      const stepAdrs = withWord3(withWord2(adrs, j + 1), ti);
      node = hashH(prim, p, pkSeed, stepAdrs, concat([sibling, node]));
    }
  }
  return node;
}

export function xmssSign(
  prim: Primitives,
  p: Parameters,
  msg: Uint8Array,
  skSeed: Uint8Array,
  idx: number,
  pkSeed: Uint8Array,
  adrs: Adrs,
): Uint8Array {
  const authChunks: Uint8Array[] = [];
  for (let j = 0; j < p.hp; j++) {
    const siblingIndex = (idx >>> j) ^ 1;
    authChunks.push(xmssNode(prim, p, skSeed, siblingIndex, j, pkSeed, adrs));
  }
  const wsig = wotsSign(prim, p, msg, skSeed, pkSeed, withKeypair(setTypeAndClear(adrs, WOTS_HASH), idx));
  return concat([wsig, concat(authChunks)]);
}

export function xmssPkFromSig(
  prim: Primitives,
  p: Parameters,
  idx: number,
  sig: Uint8Array,
  msg: Uint8Array,
  pkSeed: Uint8Array,
  adrs: Adrs,
): Uint8Array {
  const wsigLen = p.len * p.n;
  const wsig = sliceBytes(sig, 0, wsigLen);
  const auth = sliceBytes(sig, wsigLen, wsigLen + p.hp * p.n);
  const node = wotsPkFromSig(prim, p, wsig, msg, pkSeed, withKeypair(setTypeAndClear(adrs, WOTS_HASH), idx));
  return climb(prim, p, node, idx, idx, auth, p.hp, pkSeed, setTypeAndClear(adrs, TREE));
}

export function htSign(
  prim: Primitives,
  p: Parameters,
  msg: Uint8Array,
  skSeed: Uint8Array,
  pkSeed: Uint8Array,
  idxTree: bigint,
  idxLeaf: number,
): Uint8Array {
  let root = msg;
  let tree = idxTree;
  let leaf = idxLeaf;
  const sigChunks: Uint8Array[] = [];
  const hpBig = BigInt(p.hp);
  const leafMask = (1n << hpBig) - 1n;
  for (let j = 0; j < p.d; j++) {
    const adrs = withLayerTree(j, tree);
    const s = xmssSign(prim, p, root, skSeed, leaf, pkSeed, adrs);
    sigChunks.push(s);
    if (j + 1 < p.d) {
      root = xmssPkFromSig(prim, p, leaf, s, root, pkSeed, adrs);
      leaf = Number(tree & leafMask);
      tree = tree >> hpBig;
    }
  }
  return concat(sigChunks);
}

export function htVerify(
  prim: Primitives,
  p: Parameters,
  msg: Uint8Array,
  sig: Uint8Array,
  pkSeed: Uint8Array,
  idxTree: bigint,
  idxLeaf: number,
  pkRoot: Uint8Array,
): boolean {
  let node = msg;
  let tree = idxTree;
  let leaf = idxLeaf;
  const hpBig = BigInt(p.hp);
  const leafMask = (1n << hpBig) - 1n;
  for (let j = 0; j < p.d; j++) {
    const adrs = withLayerTree(j, tree);
    const offset = j * p.xmssSignatureBytes;
    const s = sliceBytes(sig, offset, offset + p.xmssSignatureBytes);
    node = xmssPkFromSig(prim, p, leaf, s, node, pkSeed, adrs);
    leaf = Number(tree & leafMask);
    tree = tree >> hpBig;
  }
  return prim.bytesEqual(node, pkRoot);
}

export function forsSkGen(
  prim: Primitives,
  p: Parameters,
  skSeed: Uint8Array,
  pkSeed: Uint8Array,
  adrs: Adrs,
  idx: number,
): Uint8Array {
  const skAdrs = withWord3(withKeypair(setTypeAndClear(adrs, FORS_PRF), adrs.keypair), idx);
  return hashPRF(prim, p, pkSeed, skSeed, skAdrs);
}

export function forsNode(
  prim: Primitives,
  p: Parameters,
  skSeed: Uint8Array,
  index: number,
  height: number,
  pkSeed: Uint8Array,
  adrs: Adrs,
): Uint8Array {
  if (height === 0) {
    const sk = forsSkGen(prim, p, skSeed, pkSeed, adrs, index);
    return hashF(prim, p, pkSeed, withWord3(withWord2(adrs, 0), index), sk);
  }
  const lnode = forsNode(prim, p, skSeed, 2 * index, height - 1, pkSeed, adrs);
  const rnode = forsNode(prim, p, skSeed, 2 * index + 1, height - 1, pkSeed, adrs);
  return hashH(prim, p, pkSeed, withWord3(withWord2(adrs, height), index), concat([lnode, rnode]));
}

export function forsSign(
  prim: Primitives,
  p: Parameters,
  md: Uint8Array,
  skSeed: Uint8Array,
  pkSeed: Uint8Array,
  adrs: Adrs,
): Uint8Array {
  const indices = base2b(md, p.a, p.k);
  const treeChunks: Uint8Array[] = [];
  for (let i = 0; i < p.k; i++) {
    const idx = indices[i];
    const secret = forsSkGen(prim, p, skSeed, pkSeed, adrs, (i << p.a) + idx);
    const authChunks: Uint8Array[] = [];
    for (let j = 0; j < p.a; j++) {
      const sibling = (idx >>> j) ^ 1;
      authChunks.push(forsNode(prim, p, skSeed, (i << (p.a - j)) + sibling, j, pkSeed, adrs));
    }
    treeChunks.push(concat([secret, concat(authChunks)]));
  }
  return concat(treeChunks);
}

export function forsPkFromSig(
  prim: Primitives,
  p: Parameters,
  sig: Uint8Array,
  md: Uint8Array,
  pkSeed: Uint8Array,
  adrs: Adrs,
): Uint8Array {
  const indices = base2b(md, p.a, p.k);
  const rootChunks: Uint8Array[] = [];
  for (let i = 0; i < p.k; i++) {
    const idx = indices[i];
    const sk = block(p, sig, i * (p.a + 1));
    const leaf = (i << p.a) + idx;
    const node = hashF(prim, p, pkSeed, withWord3(withWord2(adrs, 0), leaf), sk);
    const authStart = (i * (p.a + 1) + 1) * p.n;
    const auth = sliceBytes(sig, authStart, authStart + p.a * p.n);
    rootChunks.push(climb(prim, p, node, idx, leaf, auth, p.a, pkSeed, adrs));
  }
  const rootsAdrs = withKeypair(setTypeAndClear(adrs, FORS_ROOTS), adrs.keypair);
  return hashT(prim, p, pkSeed, rootsAdrs, concat(rootChunks));
}

export function digestTree(p: Parameters, digest: Uint8Array): bigint {
  const raw = toInt(sliceBytes(digest, p.mdBytes, p.mdBytes + p.treeBytes));
  const mask = (1n << BigInt(p.h - p.hp)) - 1n;
  return raw & mask;
}

export function digestLeaf(p: Parameters, digest: Uint8Array): number {
  const start = p.mdBytes + p.treeBytes;
  const raw = toInt(sliceBytes(digest, start, start + p.leafBytes));
  const mask = (1n << BigInt(p.hp)) - 1n;
  return Number(raw & mask);
}

export function keygenInternalCore(
  prim: Primitives,
  p: Parameters,
  skSeed: Uint8Array,
  skPrf: Uint8Array,
  pkSeed: Uint8Array,
): CoreKeyPair {
  const adrs = withLayerTree(p.d - 1, 0n);
  const pkRoot = xmssNode(prim, p, skSeed, 0, p.hp, pkSeed, adrs);
  return {
    secretKey: concat([skSeed, skPrf, pkSeed, pkRoot]),
    publicKey: concat([pkSeed, pkRoot]),
  };
}

export function signInternalCore(
  prim: Primitives,
  p: Parameters,
  msg: Uint8Array,
  sk: Uint8Array,
  addrnd: Uint8Array,
): Uint8Array {
  const skSeed = block(p, sk, 0);
  const skPrf = block(p, sk, 1);
  const pkSeed = block(p, sk, 2);
  const pkRoot = block(p, sk, 3);
  const r = hashPRFmsg(prim, p, skPrf, addrnd, msg);
  const digest = hashHmsg(prim, p, r, pkSeed, pkRoot, msg);
  const md = sliceBytes(digest, 0, p.mdBytes);
  const idxTree = digestTree(p, digest);
  const idxLeaf = digestLeaf(p, digest);
  const adrs = withKeypair(setTypeAndClear(withLayerTree(0, idxTree), FORS_TREE), idxLeaf);
  const sigFors = forsSign(prim, p, md, skSeed, pkSeed, adrs);
  const pkFors = forsPkFromSig(prim, p, sigFors, md, pkSeed, adrs);
  const sigHt = htSign(prim, p, pkFors, skSeed, pkSeed, idxTree, idxLeaf);
  return concat([r, sigFors, sigHt]);
}

export function verifyInternalCore(
  prim: Primitives,
  p: Parameters,
  msg: Uint8Array,
  sig: Uint8Array,
  pk: Uint8Array,
): boolean {
  if (sig.length !== p.signatureBytes) {
    return false;
  }
  const pkSeed = block(p, pk, 0);
  const pkRoot = block(p, pk, 1);
  const r = sliceBytes(sig, 0, p.n);
  const sigFors = sliceBytes(sig, p.n, p.n + p.forsSignatureBytes);
  const sigHt = sliceBytes(sig, p.n + p.forsSignatureBytes, sig.length);
  const digest = hashHmsg(prim, p, r, pkSeed, pkRoot, msg);
  const md = sliceBytes(digest, 0, p.mdBytes);
  const idxTree = digestTree(p, digest);
  const idxLeaf = digestLeaf(p, digest);
  const adrs = withKeypair(setTypeAndClear(withLayerTree(0, idxTree), FORS_TREE), idxLeaf);
  const pkFors = forsPkFromSig(prim, p, sigFors, md, pkSeed, adrs);
  return htVerify(prim, p, pkFors, sigHt, pkSeed, idxTree, idxLeaf, pkRoot);
}

export function withContext(msg: Uint8Array, ctx: Uint8Array): Uint8Array {
  return concat([toByte(0, 1), toByte(ctx.length, 1), ctx, msg]);
}

export function signCore(
  prim: Primitives,
  p: Parameters,
  msg: Uint8Array,
  ctx: Uint8Array,
  sk: Uint8Array,
  addrnd: Uint8Array,
): Uint8Array | null {
  if (ctx.length > 255) {
    return null;
  }
  return signInternalCore(prim, p, withContext(msg, ctx), sk, addrnd);
}

export function verifyCore(
  prim: Primitives,
  p: Parameters,
  msg: Uint8Array,
  sig: Uint8Array,
  ctx: Uint8Array,
  pk: Uint8Array,
): boolean {
  if (ctx.length > 255) {
    return false;
  }
  return verifyInternalCore(prim, p, withContext(msg, ctx), sig, pk);
}
