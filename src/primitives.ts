/**
 * Pure CoreTS 16-bit limb cryptographic primitives for FIPS 205 SLH-DSA.
 *
 * Every arithmetic and bitwise intermediate value stays strictly in [0, 2^19)
 * (well inside V8 31-bit Smi ceiling 2^30 - 1), avoiding HeapNumber boxing,
 * negative integers, and floating-point division on secret-dependent words.
 */

import { bytesFromNumbers, concat, sliceBytes, zeroBytes } from './core-runtime.js';
import type { Primitives } from './core.js';

export interface U64State {
  readonly hi: readonly number[];
  readonly lo: readonly number[];
}

export interface U64Limbs {
  readonly l3: readonly number[];
  readonly l2: readonly number[];
  readonly l1: readonly number[];
  readonly l0: readonly number[];
}
export const K256_HI: readonly number[] = [
  0x428a, 0x7137, 0xb5c0, 0xe9b5, 0x3956, 0x59f1, 0x923f, 0xab1c,
  0xd807, 0x1283, 0x2431, 0x550c, 0x72be, 0x80de, 0x9bdc, 0xc19b,
  0xe49b, 0xefbe, 0x0fc1, 0x240c, 0x2de9, 0x4a74, 0x5cb0, 0x76f9,
  0x983e, 0xa831, 0xb003, 0xbf59, 0xc6e0, 0xd5a7, 0x06ca, 0x1429,
  0x27b7, 0x2e1b, 0x4d2c, 0x5338, 0x650a, 0x766a, 0x81c2, 0x9272,
  0xa2bf, 0xa81a, 0xc24b, 0xc76c, 0xd192, 0xd699, 0xf40e, 0x106a,
  0x19a4, 0x1e37, 0x2748, 0x34b0, 0x391c, 0x4ed8, 0x5b9c, 0x682e,
  0x748f, 0x78a5, 0x84c8, 0x8cc7, 0x90be, 0xa450, 0xbef9, 0xc671,
];
export const K256_LO: readonly number[] = [
  0x2f98, 0x4491, 0xfbcf, 0xdba5, 0xc25b, 0x11f1, 0x82a4, 0x5ed5,
  0xaa98, 0x5b01, 0x85be, 0x7dc3, 0x5d74, 0xb1fe, 0x06a7, 0xf174,
  0x69c1, 0x4786, 0x9dc6, 0xa1cc, 0x2c6f, 0x84aa, 0xa9dc, 0x88da,
  0x5152, 0xc66d, 0x27c8, 0x7fc7, 0x0bf3, 0x9147, 0x6351, 0x2967,
  0x0a85, 0x2138, 0x6dfc, 0x0d13, 0x7354, 0x0abb, 0xc92e, 0x2c85,
  0xe8a1, 0x664b, 0x8b70, 0x51a3, 0xe819, 0x0624, 0x3585, 0xa070,
  0xc116, 0x6c08, 0x774c, 0xbcb5, 0x0cb3, 0xaa4a, 0xca4f, 0x6ff3,
  0x82ee, 0x636f, 0x7814, 0x0208, 0xfffa, 0x6ceb, 0xa3f7, 0x78f2,
];
export const H256_HI: readonly number[] = [
  0x6a09, 0xbb67, 0x3c6e, 0xa54f, 0x510e, 0x9b05, 0x1f83, 0x5be0,
];
export const H256_LO: readonly number[] = [
  0xe667, 0xae85, 0xf372, 0xf53a, 0x527f, 0x688c, 0xd9ab, 0xcd19,
];
export const K512_3: readonly number[] = [
  0x428a, 0x7137, 0xb5c0, 0xe9b5, 0x3956, 0x59f1, 0x923f, 0xab1c,
  0xd807, 0x1283, 0x2431, 0x550c, 0x72be, 0x80de, 0x9bdc, 0xc19b,
  0xe49b, 0xefbe, 0x0fc1, 0x240c, 0x2de9, 0x4a74, 0x5cb0, 0x76f9,
  0x983e, 0xa831, 0xb003, 0xbf59, 0xc6e0, 0xd5a7, 0x06ca, 0x1429,
  0x27b7, 0x2e1b, 0x4d2c, 0x5338, 0x650a, 0x766a, 0x81c2, 0x9272,
  0xa2bf, 0xa81a, 0xc24b, 0xc76c, 0xd192, 0xd699, 0xf40e, 0x106a,
  0x19a4, 0x1e37, 0x2748, 0x34b0, 0x391c, 0x4ed8, 0x5b9c, 0x682e,
  0x748f, 0x78a5, 0x84c8, 0x8cc7, 0x90be, 0xa450, 0xbef9, 0xc671,
  0xca27, 0xd186, 0xeada, 0xf57d, 0x06f0, 0x0a63, 0x113f, 0x1b71,
  0x28db, 0x32ca, 0x3c9e, 0x431d, 0x4cc5, 0x597f, 0x5fcb, 0x6c44,
];
export const K512_2: readonly number[] = [
  0x2f98, 0x4491, 0xfbcf, 0xdba5, 0xc25b, 0x11f1, 0x82a4, 0x5ed5,
  0xaa98, 0x5b01, 0x85be, 0x7dc3, 0x5d74, 0xb1fe, 0x06a7, 0xf174,
  0x69c1, 0x4786, 0x9dc6, 0xa1cc, 0x2c6f, 0x84aa, 0xa9dc, 0x88da,
  0x5152, 0xc66d, 0x27c8, 0x7fc7, 0x0bf3, 0x9147, 0x6351, 0x2967,
  0x0a85, 0x2138, 0x6dfc, 0x0d13, 0x7354, 0x0abb, 0xc92e, 0x2c85,
  0xe8a1, 0x664b, 0x8b70, 0x51a3, 0xe819, 0x0624, 0x3585, 0xa070,
  0xc116, 0x6c08, 0x774c, 0xbcb5, 0x0cb3, 0xaa4a, 0xca4f, 0x6ff3,
  0x82ee, 0x636f, 0x7814, 0x0208, 0xfffa, 0x6ceb, 0xa3f7, 0x78f2,
  0x3ece, 0xb8c7, 0x7dd6, 0x4f7f, 0x67aa, 0x7dc5, 0x9804, 0x0b35,
  0x77f5, 0xab7b, 0xbe0a, 0x67c4, 0xd4be, 0x299c, 0x6fab, 0x198c,
];
export const K512_1: readonly number[] = [
  0xd728, 0x23ef, 0xec4d, 0x8189, 0xf348, 0xb605, 0xaf19, 0xda6d,
  0xa303, 0x4570, 0x4ee4, 0xd5ff, 0xf27b, 0x3b16, 0x25c7, 0xcf69,
  0x9ef1, 0x384f, 0x8b8c, 0x77ac, 0x592b, 0x6ea6, 0xbd41, 0x8311,
  0xee66, 0x2db4, 0x98fb, 0xbeef, 0x3da8, 0x930a, 0xe003, 0x0a0e,
  0x46d2, 0x5c26, 0x5ac4, 0x9d95, 0x8baf, 0x3c77, 0x47ed, 0x1482,
  0x4cf1, 0xbc42, 0xd0f8, 0x0654, 0xd6ef, 0x5565, 0x5771, 0x32bb,
  0xb8d2, 0x5141, 0xdf8e, 0xe19b, 0xc5c9, 0xe341, 0x7763, 0xd6b2,
  0x5def, 0x4317, 0xa1f0, 0x1a64, 0x2363, 0xde82, 0xb2c6, 0xe372,
  0xea26, 0x21c0, 0xcde0, 0xee6e, 0x7217, 0xa2c8, 0xbef9, 0x131c,
  0x2304, 0x40c7, 0x15c9, 0x9c10, 0xcb3e, 0xfc65, 0x3ad6, 0x4a47,
];
export const K512_0: readonly number[] = [
  0xae22, 0x65cd, 0x3b2f, 0xdbbc, 0xb538, 0xd019, 0x4f9b, 0x8118,
  0x0242, 0x6fbe, 0xb28c, 0xb4e2, 0x896f, 0x96b1, 0x1235, 0x2694,
  0x4ad2, 0x25e3, 0xd5b5, 0x9c65, 0x0275, 0xe483, 0xfbd4, 0x53b5,
  0xdfab, 0x3210, 0x213f, 0x0ee4, 0x8fc2, 0xa725, 0x826f, 0x6e70,
  0x2ffc, 0xc926, 0x2aed, 0xb3df, 0x63de, 0xb2a8, 0xaee6, 0x353b,
  0x0364, 0x3001, 0x9791, 0xbe30, 0x5218, 0xa910, 0x202a, 0xd1b8,
  0xd0c8, 0xab53, 0xeb99, 0x48a8, 0x5a63, 0x8acb, 0xe373, 0xb8a3,
  0xb2fc, 0x2f60, 0xab72, 0x39ec, 0x1e28, 0xbde9, 0x7915, 0x532b,
  0x619c, 0xc207, 0xeb1e, 0xd178, 0x6fba, 0x98a6, 0x0dae, 0x471b,
  0x7d84, 0x2493, 0xbebc, 0x0d4c, 0x42b6, 0x7e2a, 0xfaec, 0x5817,
];
export const H512_3: readonly number[] = [
  0x6a09, 0xbb67, 0x3c6e, 0xa54f, 0x510e, 0x9b05, 0x1f83, 0x5be0,
];
export const H512_2: readonly number[] = [
  0xe667, 0xae85, 0xf372, 0xf53a, 0x527f, 0x688c, 0xd9ab, 0xcd19,
];
export const H512_1: readonly number[] = [
  0xf3bc, 0x84ca, 0xfe94, 0x5f1d, 0xade6, 0x2b3e, 0xfb41, 0x137e,
];
export const H512_0: readonly number[] = [
  0xc908, 0xa73b, 0xf82b, 0x36f1, 0x82d1, 0x6c1f, 0xbd6b, 0x2179,
];
export const KECCAK_ROT_Q: readonly number[] = [0, 0, 3, 1, 1, 2, 2, 0, 3, 1, 0, 0, 2, 1, 2, 2, 2, 0, 1, 0, 1, 0, 3, 3, 0];
export const KECCAK_ROT_S: readonly number[] = [0, 1, 14, 12, 11, 4, 12, 6, 7, 4, 3, 10, 11, 9, 7, 9, 13, 15, 5, 8, 2, 2, 13, 8, 14];
export const KECCAK_ROT_RS: readonly number[] = [16, 15, 2, 4, 5, 12, 4, 10, 9, 12, 13, 6, 5, 7, 9, 7, 3, 1, 11, 8, 14, 14, 3, 8, 2];
export const KECCAK_ROT_MASK: readonly number[] = [0xffff, 0x7fff, 0x0003, 0x000f, 0x001f, 0x0fff, 0x000f, 0x03ff, 0x01ff, 0x0fff, 0x1fff, 0x003f, 0x001f, 0x007f, 0x01ff, 0x007f, 0x0007, 0x0001, 0x07ff, 0x00ff, 0x3fff, 0x3fff, 0x0007, 0x00ff, 0x0003];
export const KECCAK_RC_3: readonly number[] = [
  0x0000, 0x0000, 0x8000, 0x8000, 0x0000, 0x0000, 0x8000, 0x8000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x8000, 0x8000, 0x8000,
  0x8000, 0x8000, 0x0000, 0x8000, 0x8000, 0x8000, 0x0000, 0x8000,
];
export const KECCAK_RC_2: readonly number[] = [
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
];
export const KECCAK_RC_1: readonly number[] = [
  0x0000, 0x0000, 0x0000, 0x8000, 0x0000, 0x8000, 0x8000, 0x0000,
  0x0000, 0x0000, 0x8000, 0x8000, 0x8000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x8000, 0x8000, 0x0000, 0x8000, 0x8000,
];
export const KECCAK_RC_0: readonly number[] = [
  0x0001, 0x8082, 0x808a, 0x8000, 0x808b, 0x0001, 0x8081, 0x8009,
  0x008a, 0x0088, 0x8009, 0x000a, 0x808b, 0x008b, 0x8089, 0x8003,
  0x8002, 0x0080, 0x800a, 0x000a, 0x8081, 0x8080, 0x0001, 0x8008,
];

export function primToByteBig(value: bigint, len: number): Uint8Array {
  const out: number[] = [];
  for (let i = 0; i < len; i++) {
    const shift = BigInt((len - 1 - i) * 8);
    out.push(Number((value >> shift) & 255n));
  }
  return bytesFromNumbers(out);
}

export function sha256Pad(msg: Uint8Array): Uint8Array {
  const padZero = (119 - (msg.length % 64)) % 64;
  const bitLen = BigInt(msg.length) << 3n;
  return concat([msg, bytesFromNumbers([0x80]), zeroBytes(padZero), primToByteBig(bitLen, 8)]);
}

export function sha256Compress(stHi: readonly number[], stLo: readonly number[], block: Uint8Array): U64State {
  const wHi: number[] = [];
  const wLo: number[] = [];
  for (let i = 0; i < 16; i++) {
    const j = 4 * i;
    wHi.push((block[j] << 8) | block[j + 1]);
    wLo.push((block[j + 2] << 8) | block[j + 3]);
  }
  for (let t = 0; t < 48; t++) {
    const idx = t + 16;
    const xh = wHi[idx - 15];
    const xl = wLo[idx - 15];
    const s0h = ((xh >>> 7) | ((xl & 0x007f) << 9)) ^ ((xl >>> 2) | ((xh & 0x0003) << 14)) ^ (xh >>> 3);
    const s0l = ((xl >>> 7) | ((xh & 0x007f) << 9)) ^ ((xh >>> 2) | ((xl & 0x0003) << 14)) ^ ((xl >>> 3) | ((xh & 0x0007) << 13));
    const yh = wHi[idx - 2];
    const yl = wLo[idx - 2];
    const s1h = ((yl >>> 1) | ((yh & 0x0001) << 15)) ^ ((yl >>> 3) | ((yh & 0x0007) << 13)) ^ (yh >>> 10);
    const s1l = ((yh >>> 1) | ((yl & 0x0001) << 15)) ^ ((yh >>> 3) | ((yl & 0x0007) << 13)) ^ ((yl >>> 10) | ((yh & 0x03ff) << 6));
    const loSum = s1l + wLo[idx - 7] + s0l + wLo[idx - 16];
    const hiSum = s1h + wHi[idx - 7] + s0h + wHi[idx - 16] + (loSum >>> 16);
    wLo.push(loSum & 0xffff);
    wHi.push(hiSum & 0xffff);
  }
  let ah = stHi[0];
  let al = stLo[0];
  let bh = stHi[1];
  let bl = stLo[1];
  let ch = stHi[2];
  let cl = stLo[2];
  let dh = stHi[3];
  let dl = stLo[3];
  let eh = stHi[4];
  let el = stLo[4];
  let fh = stHi[5];
  let fl = stLo[5];
  let gh = stHi[6];
  let gl = stLo[6];
  let hh = stHi[7];
  let hl = stLo[7];
  for (let t = 0; t < 64; t++) {
    const S1h = ((eh >>> 6) | ((el & 0x003f) << 10)) ^ ((eh >>> 11) | ((el & 0x07ff) << 5)) ^ ((el >>> 9) | ((eh & 0x01ff) << 7));
    const S1l = ((el >>> 6) | ((eh & 0x003f) << 10)) ^ ((el >>> 11) | ((eh & 0x07ff) << 5)) ^ ((eh >>> 9) | ((el & 0x01ff) << 7));
    const chh = (eh & fh) ^ ((eh ^ 0xffff) & gh);
    const chl = (el & fl) ^ ((el ^ 0xffff) & gl);
    const t1LoSum = hl + S1l + chl + K256_LO[t] + wLo[t];
    const t1l = t1LoSum & 0xffff;
    const t1h = (hh + S1h + chh + K256_HI[t] + wHi[t] + (t1LoSum >>> 16)) & 0xffff;
    const S0h = ((ah >>> 2) | ((al & 0x0003) << 14)) ^ ((ah >>> 13) | ((al & 0x1fff) << 3)) ^ ((al >>> 6) | ((ah & 0x003f) << 10));
    const S0l = ((al >>> 2) | ((ah & 0x0003) << 14)) ^ ((al >>> 13) | ((ah & 0x1fff) << 3)) ^ ((ah >>> 6) | ((al & 0x003f) << 10));
    const majh = (ah & bh) ^ (ah & ch) ^ (bh & ch);
    const majl = (al & bl) ^ (al & cl) ^ (bl & cl);
    const t2LoSum = S0l + majl;
    const t2l = t2LoSum & 0xffff;
    const t2h = (S0h + majh + (t2LoSum >>> 16)) & 0xffff;
    const newELoSum = dl + t1l;
    const newALoSum = t1l + t2l;
    hh = gh;
    hl = gl;
    gh = fh;
    gl = fl;
    fh = eh;
    fl = el;
    el = newELoSum & 0xffff;
    eh = (dh + t1h + (newELoSum >>> 16)) & 0xffff;
    dh = ch;
    dl = cl;
    ch = bh;
    cl = bl;
    bh = ah;
    bl = al;
    al = newALoSum & 0xffff;
    ah = (t1h + t2h + (newALoSum >>> 16)) & 0xffff;
  }
  const addH: number[] = [ah, bh, ch, dh, eh, fh, gh, hh];
  const addL: number[] = [al, bl, cl, dl, el, fl, gl, hl];
  const outHi: number[] = [];
  const outLo: number[] = [];
  for (let i = 0; i < 8; i++) {
    const s = stLo[i] + addL[i];
    outLo.push(s & 0xffff);
    outHi.push((stHi[i] + addH[i] + (s >>> 16)) & 0xffff);
  }
  return { hi: outHi, lo: outLo };
}

export function sha256Core(msg: Uint8Array): Uint8Array {
  const p = sha256Pad(msg);
  let stHi: readonly number[] = H256_HI;
  let stLo: readonly number[] = H256_LO;
  const blocks = Math.floor(p.length / 64);
  for (let k = 0; k < blocks; k++) {
    const nxt = sha256Compress(stHi, stLo, sliceBytes(p, 64 * k, 64 * k + 64));
    stHi = nxt.hi;
    stLo = nxt.lo;
  }
  const chunks: Uint8Array[] = [];
  for (let i = 0; i < 8; i++) {
    const h = stHi[i];
    const l = stLo[i];
    chunks.push(bytesFromNumbers([(h >>> 8) & 255, h & 255, (l >>> 8) & 255, l & 255]));
  }
  return concat(chunks);
}

export function sha512Pad(msg: Uint8Array): Uint8Array {
  const padZero = (239 - (msg.length % 128)) % 128;
  const bitLen = BigInt(msg.length) << 3n;
  return concat([msg, bytesFromNumbers([0x80]), zeroBytes(padZero), primToByteBig(bitLen, 16)]);
}

export function sha512Compress(
  st3: readonly number[],
  st2: readonly number[],
  st1: readonly number[],
  st0: readonly number[],
  block: Uint8Array,
): U64Limbs {
  const w3: number[] = [];
  const w2: number[] = [];
  const w1: number[] = [];
  const w0: number[] = [];
  for (let i = 0; i < 16; i++) {
    const j = 8 * i;
    w3.push((block[j] << 8) | block[j + 1]);
    w2.push((block[j + 2] << 8) | block[j + 3]);
    w1.push((block[j + 4] << 8) | block[j + 5]);
    w0.push((block[j + 6] << 8) | block[j + 7]);
  }
  for (let t = 0; t < 64; t++) {
    const idx = t + 16;
    const x3 = w3[idx - 15];
    const x2 = w2[idx - 15];
    const x1 = w1[idx - 15];
    const x0 = w0[idx - 15];
    const s03 = ((x3 >>> 1) | ((x0 & 0x0001) << 15)) ^ ((x3 >>> 8) | ((x0 & 0x00ff) << 8)) ^ (x3 >>> 7);
    const s02 = ((x2 >>> 1) | ((x3 & 0x0001) << 15)) ^ ((x2 >>> 8) | ((x3 & 0x00ff) << 8)) ^ ((x2 >>> 7) | ((x3 & 0x007f) << 9));
    const s01 = ((x1 >>> 1) | ((x2 & 0x0001) << 15)) ^ ((x1 >>> 8) | ((x2 & 0x00ff) << 8)) ^ ((x1 >>> 7) | ((x2 & 0x007f) << 9));
    const s00 = ((x0 >>> 1) | ((x1 & 0x0001) << 15)) ^ ((x0 >>> 8) | ((x1 & 0x00ff) << 8)) ^ ((x0 >>> 7) | ((x1 & 0x007f) << 9));
    const y3 = w3[idx - 2];
    const y2 = w2[idx - 2];
    const y1 = w1[idx - 2];
    const y0 = w0[idx - 2];
    const s13 = ((y0 >>> 3) | ((y1 & 0x0007) << 13)) ^ ((y2 >>> 13) | ((y3 & 0x1fff) << 3)) ^ (y3 >>> 6);
    const s12 = ((y3 >>> 3) | ((y0 & 0x0007) << 13)) ^ ((y1 >>> 13) | ((y2 & 0x1fff) << 3)) ^ ((y2 >>> 6) | ((y3 & 0x003f) << 10));
    const s11 = ((y2 >>> 3) | ((y3 & 0x0007) << 13)) ^ ((y0 >>> 13) | ((y1 & 0x1fff) << 3)) ^ ((y1 >>> 6) | ((y2 & 0x003f) << 10));
    const s10 = ((y1 >>> 3) | ((y2 & 0x0007) << 13)) ^ ((y3 >>> 13) | ((y0 & 0x1fff) << 3)) ^ ((y0 >>> 6) | ((y1 & 0x003f) << 10));
    const sum0 = s10 + w0[idx - 7] + s00 + w0[idx - 16];
    const sum1 = s11 + w1[idx - 7] + s01 + w1[idx - 16] + (sum0 >>> 16);
    const sum2 = s12 + w2[idx - 7] + s02 + w2[idx - 16] + (sum1 >>> 16);
    const sum3 = s13 + w3[idx - 7] + s03 + w3[idx - 16] + (sum2 >>> 16);
    w0.push(sum0 & 0xffff);
    w1.push(sum1 & 0xffff);
    w2.push(sum2 & 0xffff);
    w3.push(sum3 & 0xffff);
  }
  let a3 = st3[0];
  let a2 = st2[0];
  let a1 = st1[0];
  let a0 = st0[0];
  let b3 = st3[1];
  let b2 = st2[1];
  let b1 = st1[1];
  let b0 = st0[1];
  let c3 = st3[2];
  let c2 = st2[2];
  let c1 = st1[2];
  let c0 = st0[2];
  let d3 = st3[3];
  let d2 = st2[3];
  let d1 = st1[3];
  let d0 = st0[3];
  let e3 = st3[4];
  let e2 = st2[4];
  let e1 = st1[4];
  let e0 = st0[4];
  let f3 = st3[5];
  let f2 = st2[5];
  let f1 = st1[5];
  let f0 = st0[5];
  let g3 = st3[6];
  let g2 = st2[6];
  let g1 = st1[6];
  let g0 = st0[6];
  let h3 = st3[7];
  let h2 = st2[7];
  let h1 = st1[7];
  let h0 = st0[7];
  for (let t = 0; t < 80; t++) {
    const S13 = ((e3 >>> 14) | ((e0 & 0x3fff) << 2)) ^ ((e0 >>> 2) | ((e1 & 0x0003) << 14)) ^ ((e1 >>> 9) | ((e2 & 0x01ff) << 7));
    const S12 = ((e2 >>> 14) | ((e3 & 0x3fff) << 2)) ^ ((e3 >>> 2) | ((e0 & 0x0003) << 14)) ^ ((e0 >>> 9) | ((e1 & 0x01ff) << 7));
    const S11 = ((e1 >>> 14) | ((e2 & 0x3fff) << 2)) ^ ((e2 >>> 2) | ((e3 & 0x0003) << 14)) ^ ((e3 >>> 9) | ((e0 & 0x01ff) << 7));
    const S10 = ((e0 >>> 14) | ((e1 & 0x3fff) << 2)) ^ ((e1 >>> 2) | ((e2 & 0x0003) << 14)) ^ ((e2 >>> 9) | ((e3 & 0x01ff) << 7));
    const ch3 = (e3 & f3) ^ ((e3 ^ 0xffff) & g3);
    const ch2 = (e2 & f2) ^ ((e2 ^ 0xffff) & g2);
    const ch1 = (e1 & f1) ^ ((e1 ^ 0xffff) & g1);
    const ch0 = (e0 & f0) ^ ((e0 ^ 0xffff) & g0);
    const t1s0 = h0 + S10 + ch0 + K512_0[t] + w0[t];
    const t10 = t1s0 & 0xffff;
    const t1s1 = h1 + S11 + ch1 + K512_1[t] + w1[t] + (t1s0 >>> 16);
    const t11 = t1s1 & 0xffff;
    const t1s2 = h2 + S12 + ch2 + K512_2[t] + w2[t] + (t1s1 >>> 16);
    const t12 = t1s2 & 0xffff;
    const t13 = (h3 + S13 + ch3 + K512_3[t] + w3[t] + (t1s2 >>> 16)) & 0xffff;
    const S03 = ((a0 >>> 12) | ((a1 & 0x0fff) << 4)) ^ ((a1 >>> 2) | ((a2 & 0x0003) << 14)) ^ ((a1 >>> 7) | ((a2 & 0x007f) << 9));
    const S02 = ((a3 >>> 12) | ((a0 & 0x0fff) << 4)) ^ ((a0 >>> 2) | ((a1 & 0x0003) << 14)) ^ ((a0 >>> 7) | ((a1 & 0x007f) << 9));
    const S01 = ((a2 >>> 12) | ((a3 & 0x0fff) << 4)) ^ ((a3 >>> 2) | ((a0 & 0x0003) << 14)) ^ ((a3 >>> 7) | ((a0 & 0x007f) << 9));
    const S00 = ((a1 >>> 12) | ((a2 & 0x0fff) << 4)) ^ ((a2 >>> 2) | ((a3 & 0x0003) << 14)) ^ ((a2 >>> 7) | ((a3 & 0x007f) << 9));
    const maj3 = (a3 & b3) ^ (a3 & c3) ^ (b3 & c3);
    const maj2 = (a2 & b2) ^ (a2 & c2) ^ (b2 & c2);
    const maj1 = (a1 & b1) ^ (a1 & c1) ^ (b1 & c1);
    const maj0 = (a0 & b0) ^ (a0 & c0) ^ (b0 & c0);
    const t2s0 = S00 + maj0;
    const t20 = t2s0 & 0xffff;
    const t2s1 = S01 + maj1 + (t2s0 >>> 16);
    const t21 = t2s1 & 0xffff;
    const t2s2 = S02 + maj2 + (t2s1 >>> 16);
    const t22 = t2s2 & 0xffff;
    const t23 = (S03 + maj3 + (t2s2 >>> 16)) & 0xffff;
    const ne0 = d0 + t10;
    const ne1 = d1 + t11 + (ne0 >>> 16);
    const ne2 = d2 + t12 + (ne1 >>> 16);
    const ne3 = (d3 + t13 + (ne2 >>> 16)) & 0xffff;
    const na0 = t10 + t20;
    const na1 = t11 + t21 + (na0 >>> 16);
    const na2 = t12 + t22 + (na1 >>> 16);
    const na3 = (t13 + t23 + (na2 >>> 16)) & 0xffff;
    h3 = g3;
    h2 = g2;
    h1 = g1;
    h0 = g0;
    g3 = f3;
    g2 = f2;
    g1 = f1;
    g0 = f0;
    f3 = e3;
    f2 = e2;
    f1 = e1;
    f0 = e0;
    e3 = ne3;
    e2 = ne2 & 0xffff;
    e1 = ne1 & 0xffff;
    e0 = ne0 & 0xffff;
    d3 = c3;
    d2 = c2;
    d1 = c1;
    d0 = c0;
    c3 = b3;
    c2 = b2;
    c1 = b1;
    c0 = b0;
    b3 = a3;
    b2 = a2;
    b1 = a1;
    b0 = a0;
    a3 = na3;
    a2 = na2 & 0xffff;
    a1 = na1 & 0xffff;
    a0 = na0 & 0xffff;
  }
  const add3: number[] = [a3, b3, c3, d3, e3, f3, g3, h3];
  const add2: number[] = [a2, b2, c2, d2, e2, f2, g2, h2];
  const add1: number[] = [a1, b1, c1, d1, e1, f1, g1, h1];
  const add0: number[] = [a0, b0, c0, d0, e0, f0, g0, h0];
  const out3: number[] = [];
  const out2: number[] = [];
  const out1: number[] = [];
  const out0: number[] = [];
  for (let i = 0; i < 8; i++) {
    const s0 = st0[i] + add0[i];
    const s1 = st1[i] + add1[i] + (s0 >>> 16);
    const s2 = st2[i] + add2[i] + (s1 >>> 16);
    const s3 = st3[i] + add3[i] + (s2 >>> 16);
    out0.push(s0 & 0xffff);
    out1.push(s1 & 0xffff);
    out2.push(s2 & 0xffff);
    out3.push(s3 & 0xffff);
  }
  return { l3: out3, l2: out2, l1: out1, l0: out0 };
}

export function sha512Core(msg: Uint8Array): Uint8Array {
  const p = sha512Pad(msg);
  let st3: readonly number[] = H512_3;
  let st2: readonly number[] = H512_2;
  let st1: readonly number[] = H512_1;
  let st0: readonly number[] = H512_0;
  const blocks = Math.floor(p.length / 128);
  for (let k = 0; k < blocks; k++) {
    const nxt = sha512Compress(st3, st2, st1, st0, sliceBytes(p, 128 * k, 128 * k + 128));
    st3 = nxt.l3;
    st2 = nxt.l2;
    st1 = nxt.l1;
    st0 = nxt.l0;
  }
  const chunks: Uint8Array[] = [];
  for (let i = 0; i < 8; i++) {
    const v3 = st3[i];
    const v2 = st2[i];
    const v1 = st1[i];
    const v0 = st0[i];
    chunks.push(bytesFromNumbers([
      (v3 >>> 8) & 255, v3 & 255,
      (v2 >>> 8) & 255, v2 & 255,
      (v1 >>> 8) & 255, v1 & 255,
      (v0 >>> 8) & 255, v0 & 255,
    ]));
  }
  return concat(chunks);
}

export function keccakRound(
  l3: readonly number[],
  l2: readonly number[],
  l1: readonly number[],
  l0: readonly number[],
  r: number,
): U64Limbs {
  const c3: number[] = [];
  const c2: number[] = [];
  const c1: number[] = [];
  const c0: number[] = [];
  for (let x = 0; x < 5; x++) {
    c3.push(l3[x] ^ l3[x + 5] ^ l3[x + 10] ^ l3[x + 15] ^ l3[x + 20]);
    c2.push(l2[x] ^ l2[x + 5] ^ l2[x + 10] ^ l2[x + 15] ^ l2[x + 20]);
    c1.push(l1[x] ^ l1[x + 5] ^ l1[x + 10] ^ l1[x + 15] ^ l1[x + 20]);
    c0.push(l0[x] ^ l0[x + 5] ^ l0[x + 10] ^ l0[x + 15] ^ l0[x + 20]);
  }
  const d3: number[] = [];
  const d2: number[] = [];
  const d1: number[] = [];
  const d0: number[] = [];
  for (let x = 0; x < 5; x++) {
    const x4 = (x + 4) % 5;
    const x1 = (x + 1) % 5;
    d3.push(c3[x4] ^ (((c3[x1] & 0x7fff) << 1) | (c2[x1] >>> 15)));
    d2.push(c2[x4] ^ (((c2[x1] & 0x7fff) << 1) | (c1[x1] >>> 15)));
    d1.push(c1[x4] ^ (((c1[x1] & 0x7fff) << 1) | (c0[x1] >>> 15)));
    d0.push(c0[x4] ^ (((c0[x1] & 0x7fff) << 1) | (c3[x1] >>> 15)));
  }
  const b3: number[] = [];
  const b2: number[] = [];
  const b1: number[] = [];
  const b0: number[] = [];
  for (let i = 0; i < 25; i++) {
    const x = i % 5;
    const y = Math.floor(i / 5);
    const src = ((x + 3 * y) % 5) + 5 * x;
    const col = src % 5;
    const t3 = l3[src] ^ d3[col];
    const t2 = l2[src] ^ d2[col];
    const t1 = l1[src] ^ d1[col];
    const t0 = l0[src] ^ d0[col];
    const q = KECCAK_ROT_Q[src];
    const s = KECCAK_ROT_S[src];
    const rs = KECCAK_ROT_RS[src];
    const mask = KECCAK_ROT_MASK[src];
    let p3 = t3;
    let p2 = t2;
    let p1 = t1;
    let p0 = t0;
    if (q === 1) {
      p3 = t2;
      p2 = t1;
      p1 = t0;
      p0 = t3;
    } else {
      if (q === 2) {
        p3 = t1;
        p2 = t0;
        p1 = t3;
        p0 = t2;
      } else {
        if (q === 3) {
          p3 = t0;
          p2 = t3;
          p1 = t2;
          p0 = t1;
        }
      }
    }
    b3.push(((p3 & mask) << s) | (p2 >>> rs));
    b2.push(((p2 & mask) << s) | (p1 >>> rs));
    b1.push(((p1 & mask) << s) | (p0 >>> rs));
    b0.push(((p0 & mask) << s) | (p3 >>> rs));
  }
  const n3: number[] = [];
  const n2: number[] = [];
  const n1: number[] = [];
  const n0: number[] = [];
  for (let i = 0; i < 25; i++) {
    const row = Math.floor(i / 5) * 5;
    const i1 = row + ((i + 1) % 5);
    const i2 = row + ((i + 2) % 5);
    const v3 = b3[i] ^ ((b3[i1] ^ 0xffff) & b3[i2]);
    const v2 = b2[i] ^ ((b2[i1] ^ 0xffff) & b2[i2]);
    const v1 = b1[i] ^ ((b1[i1] ^ 0xffff) & b1[i2]);
    const v0 = b0[i] ^ ((b0[i1] ^ 0xffff) & b0[i2]);
    if (i === 0) {
      n3.push(v3 ^ KECCAK_RC_3[r]);
      n2.push(v2 ^ KECCAK_RC_2[r]);
      n1.push(v1 ^ KECCAK_RC_1[r]);
      n0.push(v0 ^ KECCAK_RC_0[r]);
    } else {
      n3.push(v3);
      n2.push(v2);
      n1.push(v1);
      n0.push(v0);
    }
  }
  return { l3: n3, l2: n2, l1: n1, l0: n0 };
}

export function keccakPermute(
  a3: readonly number[],
  a2: readonly number[],
  a1: readonly number[],
  a0: readonly number[],
): U64Limbs {
  let l3: readonly number[] = a3;
  let l2: readonly number[] = a2;
  let l1: readonly number[] = a1;
  let l0: readonly number[] = a0;
  for (let r = 0; r < 24; r++) {
    const nxt = keccakRound(l3, l2, l1, l0, r);
    l3 = nxt.l3;
    l2 = nxt.l2;
    l1 = nxt.l1;
    l0 = nxt.l0;
  }
  return { l3, l2, l1, l0 };
}

export function keccakAbsorbBlock(
  l3: readonly number[],
  l2: readonly number[],
  l1: readonly number[],
  l0: readonly number[],
  block: Uint8Array,
): U64Limbs {
  const x3: number[] = [];
  const x2: number[] = [];
  const x1: number[] = [];
  const x0: number[] = [];
  for (let lane = 0; lane < 25; lane++) {
    if (lane < 17) {
      const j = lane * 8;
      x0.push(l0[lane] ^ (block[j] | (block[j + 1] << 8)));
      x1.push(l1[lane] ^ (block[j + 2] | (block[j + 3] << 8)));
      x2.push(l2[lane] ^ (block[j + 4] | (block[j + 5] << 8)));
      x3.push(l3[lane] ^ (block[j + 6] | (block[j + 7] << 8)));
    } else {
      x0.push(l0[lane]);
      x1.push(l1[lane]);
      x2.push(l2[lane]);
      x3.push(l3[lane]);
    }
  }
  return keccakPermute(x3, x2, x1, x0);
}

export function shake256Core(msg: Uint8Array, outLen: number): Uint8Array {
  const init3: number[] = [];
  const init2: number[] = [];
  const init1: number[] = [];
  const init0: number[] = [];
  for (let i = 0; i < 25; i++) {
    init3.push(0);
    init2.push(0);
    init1.push(0);
    init0.push(0);
  }
  let l3: readonly number[] = init3;
  let l2: readonly number[] = init2;
  let l1: readonly number[] = init1;
  let l0: readonly number[] = init0;
  const fullBlocks = Math.floor(msg.length / 136);
  for (let b = 0; b < fullBlocks; b++) {
    const nxt = keccakAbsorbBlock(l3, l2, l1, l0, sliceBytes(msg, b * 136, b * 136 + 136));
    l3 = nxt.l3;
    l2 = nxt.l2;
    l1 = nxt.l1;
    l0 = nxt.l0;
  }
  const rem = msg.length - fullBlocks * 136;
  const tailNums: number[] = [];
  for (let i = 0; i < 136; i++) {
    const base = i < rem ? msg[fullBlocks * 136 + i] : 0;
    const withDomain = i === rem ? base ^ 0x1f : base;
    const withFinal = i === 135 ? withDomain ^ 0x80 : withDomain;
    tailNums.push(withFinal);
  }
  const fin = keccakAbsorbBlock(l3, l2, l1, l0, bytesFromNumbers(tailNums));
  l3 = fin.l3;
  l2 = fin.l2;
  l1 = fin.l1;
  l0 = fin.l0;
  const outNums: number[] = [];
  let pos = 0;
  for (let i = 0; i < outLen; i++) {
    if (pos === 136) {
      const nxt = keccakPermute(l3, l2, l1, l0);
      l3 = nxt.l3;
      l2 = nxt.l2;
      l1 = nxt.l1;
      l0 = nxt.l0;
      pos = 0;
    }
    const lane = Math.floor(pos / 8);
    const bi = pos % 8;
    const limb01 = bi < 2 ? l0[lane] : l1[lane];
    const limb23 = bi < 6 ? l2[lane] : l3[lane];
    const limb = bi < 4 ? limb01 : limb23;
    outNums.push((limb >>> ((bi % 2) * 8)) & 255);
    pos = pos + 1;
  }
  return bytesFromNumbers(outNums);
}

export function hmacSha256Core(key: Uint8Array, msg: Uint8Array): Uint8Array {
  const k = key.length > 64 ? sha256Core(key) : key;
  const ipadNums: number[] = [];
  for (let i = 0; i < 64; i++) {
    const b = i < k.length ? k[i] : 0;
    ipadNums.push(b ^ 0x36);
  }
  const inner = sha256Core(concat([bytesFromNumbers(ipadNums), msg]));
  const opadNums: number[] = [];
  for (let i = 0; i < 64; i++) {
    const b = i < k.length ? k[i] : 0;
    opadNums.push(b ^ 0x5c);
  }
  return sha256Core(concat([bytesFromNumbers(opadNums), inner]));
}

export function hmacSha512Core(key: Uint8Array, msg: Uint8Array): Uint8Array {
  const k = key.length > 128 ? sha512Core(key) : key;
  const ipadNums: number[] = [];
  for (let i = 0; i < 128; i++) {
    const b = i < k.length ? k[i] : 0;
    ipadNums.push(b ^ 0x36);
  }
  const inner = sha512Core(concat([bytesFromNumbers(ipadNums), msg]));
  const opadNums: number[] = [];
  for (let i = 0; i < 128; i++) {
    const b = i < k.length ? k[i] : 0;
    opadNums.push(b ^ 0x5c);
  }
  return sha512Core(concat([bytesFromNumbers(opadNums), inner]));
}

export function bytesEqualCore(a: Uint8Array, b: Uint8Array): boolean {
  if (a.length !== b.length) {
    return false;
  }
  let diff = 0;
  for (let i = 0; i < a.length; i++) {
    diff = diff | (a[i] ^ b[i]);
  }
  return diff === 0;
}

export const VERIFIED_PRIMITIVES: Primitives = Object.freeze({
  sha256: sha256Core,
  sha512: sha512Core,
  shake256: shake256Core,
  hmacSha256: hmacSha256Core,
  hmacSha512: hmacSha512Core,
  bytesEqual: bytesEqualCore,
});
