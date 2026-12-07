/** Pure CoreTS FIPS 180-4 (SHA-256, SHA-512), FIPS 198-1 (HMAC), and FIPS 202 (SHAKE256). */

import { bytesFromNumbers, concat, sliceBytes, zeroBytes } from './core-runtime.js';

export interface Primitives {
  readonly sha256: (data: Uint8Array) => Uint8Array;
  readonly sha512: (data: Uint8Array) => Uint8Array;
  readonly shake256: (data: Uint8Array, outLen: number) => Uint8Array;
  readonly hmacSha256: (key: Uint8Array, data: Uint8Array) => Uint8Array;
  readonly hmacSha512: (key: Uint8Array, data: Uint8Array) => Uint8Array;
  readonly bytesEqual: (a: Uint8Array, b: Uint8Array) => boolean;
}

export interface U64State {
  readonly hi: readonly number[];
  readonly lo: readonly number[];
}

export const K256: readonly number[] = [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

export const H256: readonly number[] = [
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

export const K512_HI: readonly number[] = [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
  0xca273ece, 0xd186b8c7, 0xeada7dd6, 0xf57d4f7f, 0x06f067aa, 0x0a637dc5, 0x113f9804, 0x1b710b35,
  0x28db77f5, 0x32caab7b, 0x3c9ebe0a, 0x431d67c4, 0x4cc5d4be, 0x597f299c, 0x5fcb6fab, 0x6c44198c,
];

export const K512_LO: readonly number[] = [
  0xd728ae22, 0x23ef65cd, 0xec4d3b2f, 0x8189dbbc, 0xf348b538, 0xb605d019, 0xaf194f9b, 0xda6d8118,
  0xa3030242, 0x45706fbe, 0x4ee4b28c, 0xd5ffb4e2, 0xf27b896f, 0x3b1696b1, 0x25c71235, 0xcf692694,
  0x9ef14ad2, 0x384f25e3, 0x8b8cd5b5, 0x77ac9c65, 0x592b0275, 0x6ea6e483, 0xbd41fbd4, 0x831153b5,
  0xee66dfab, 0x2db43210, 0x98fb213f, 0xbeef0ee4, 0x3da88fc2, 0x930aa725, 0xe003826f, 0x0a0e6e70,
  0x46d22ffc, 0x5c26c926, 0x5ac42aed, 0x9d95b3df, 0x8baf63de, 0x3c77b2a8, 0x47edaee6, 0x1482353b,
  0x4cf10364, 0xbc423001, 0xd0f89791, 0x0654be30, 0xd6ef5218, 0x5565a910, 0x5771202a, 0x32bbd1b8,
  0xb8d2d0c8, 0x5141ab53, 0xdf8eeb99, 0xe19b48a8, 0xc5c95a63, 0xe3418acb, 0x7763e373, 0xd6b2b8a3,
  0x5defb2fc, 0x43172f60, 0xa1f0ab72, 0x1a6439ec, 0x23631e28, 0xde82bde9, 0xb2c67915, 0xe372532b,
  0xea26619c, 0x21c0c207, 0xcde0eb1e, 0xee6ed178, 0x72176fba, 0xa2c898a6, 0xbef90dae, 0x131c471b,
  0x23047d84, 0x40c72493, 0x15c9bebc, 0x9c100d4c, 0xcb3e42b6, 0xfc657e2a, 0x3ad6faec, 0x4a475817,
];

export const H512_HI: readonly number[] = [
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

export const H512_LO: readonly number[] = [
  0xf3bcc908, 0x84caa73b, 0xfe94f82b, 0x5f1d36f1,
  0xade682d1, 0x2b3e6c1f, 0xfb41bd6b, 0x137e2179,
];

export const KECCAK_ROT: readonly number[] = [
  0, 1, 62, 28, 27,
  36, 44, 6, 55, 20,
  3, 10, 43, 25, 39,
  41, 45, 15, 21, 8,
  18, 2, 61, 56, 14,
];

export const KECCAK_RC_HI: readonly number[] = [
  0x00000000, 0x00000000, 0x80000000, 0x80000000,
  0x00000000, 0x00000000, 0x80000000, 0x80000000,
  0x00000000, 0x00000000, 0x00000000, 0x00000000,
  0x00000000, 0x80000000, 0x80000000, 0x80000000,
  0x80000000, 0x80000000, 0x00000000, 0x80000000,
  0x80000000, 0x80000000, 0x00000000, 0x80000000,
];

export const KECCAK_RC_LO: readonly number[] = [
  0x00000001, 0x00008082, 0x0000808a, 0x80008000,
  0x0000808b, 0x80000001, 0x80008081, 0x00008009,
  0x0000008a, 0x00000088, 0x80008009, 0x8000000a,
  0x8000808b, 0x0000008b, 0x00008089, 0x00008003,
  0x00008002, 0x00000080, 0x0000800a, 0x8000000a,
  0x80008081, 0x00008080, 0x80000001, 0x80008008,
];

export function rotr32(x: number, r: number): number {
  return ((x >>> r) | (x << (32 - r))) >>> 0;
}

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

export function sha256Compress(st: readonly number[], block: Uint8Array): number[] {
  const w: number[] = [];
  for (let i = 0; i < 16; i++) {
    const j = 4 * i;
    w.push(((block[j] << 24) | (block[j + 1] << 16) | (block[j + 2] << 8) | block[j + 3]) >>> 0);
  }
  for (let t = 0; t < 48; t++) {
    const idx = t + 16;
    const x = w[idx - 15];
    const y = w[idx - 2];
    const s0 = (rotr32(x, 7) ^ rotr32(x, 18) ^ (x >>> 3)) >>> 0;
    const s1 = (rotr32(y, 17) ^ rotr32(y, 19) ^ (y >>> 10)) >>> 0;
    w.push((s1 + w[idx - 7] + s0 + w[idx - 16]) >>> 0);
  }
  let a = st[0];
  let b = st[1];
  let c = st[2];
  let d = st[3];
  let e = st[4];
  let f = st[5];
  let g = st[6];
  let h = st[7];
  for (let t = 0; t < 64; t++) {
    const S1 = (rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25)) >>> 0;
    const ch = ((e & f) ^ ((~e >>> 0) & g)) >>> 0;
    const t1 = (h + S1 + ch + K256[t] + w[t]) >>> 0;
    const S0 = (rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22)) >>> 0;
    const maj = ((a & b) ^ (a & c) ^ (b & c)) >>> 0;
    const t2 = (S0 + maj) >>> 0;
    h = g;
    g = f;
    f = e;
    e = (d + t1) >>> 0;
    d = c;
    c = b;
    b = a;
    a = (t1 + t2) >>> 0;
  }
  return [
    (st[0] + a) >>> 0,
    (st[1] + b) >>> 0,
    (st[2] + c) >>> 0,
    (st[3] + d) >>> 0,
    (st[4] + e) >>> 0,
    (st[5] + f) >>> 0,
    (st[6] + g) >>> 0,
    (st[7] + h) >>> 0,
  ];
}

export function sha256Core(msg: Uint8Array): Uint8Array {
  const p = sha256Pad(msg);
  let st: readonly number[] = H256;
  const blocks = Math.floor(p.length / 64);
  for (let k = 0; k < blocks; k++) {
    st = sha256Compress(st, sliceBytes(p, 64 * k, 64 * k + 64));
  }
  const chunks: Uint8Array[] = [];
  for (let i = 0; i < 8; i++) {
    const v = st[i];
    chunks.push(bytesFromNumbers([(v >>> 24) & 255, (v >>> 16) & 255, (v >>> 8) & 255, v & 255]));
  }
  return concat(chunks);
}

export function sha512Pad(msg: Uint8Array): Uint8Array {
  const padZero = (239 - (msg.length % 128)) % 128;
  const bitLen = BigInt(msg.length) << 3n;
  return concat([msg, bytesFromNumbers([0x80]), zeroBytes(padZero), primToByteBig(bitLen, 16)]);
}

export function sha512Compress(stHi: readonly number[], stLo: readonly number[], block: Uint8Array): U64State {
  const wHi: number[] = [];
  const wLo: number[] = [];
  for (let i = 0; i < 16; i++) {
    const j = 8 * i;
    wHi.push(((block[j] << 24) | (block[j + 1] << 16) | (block[j + 2] << 8) | block[j + 3]) >>> 0);
    wLo.push(((block[j + 4] << 24) | (block[j + 5] << 16) | (block[j + 6] << 8) | block[j + 7]) >>> 0);
  }
  for (let t = 0; t < 64; t++) {
    const idx = t + 16;
    const xh = wHi[idx - 15];
    const xl = wLo[idx - 15];
    const s0h = (((xh >>> 1) | (xl << 31)) ^ ((xh >>> 8) | (xl << 24)) ^ (xh >>> 7)) >>> 0;
    const s0l = (((xl >>> 1) | (xh << 31)) ^ ((xl >>> 8) | (xh << 24)) ^ ((xl >>> 7) | (xh << 25))) >>> 0;
    const yh = wHi[idx - 2];
    const yl = wLo[idx - 2];
    const s1h = (((yh >>> 19) | (yl << 13)) ^ ((yl >>> 29) | (yh << 3)) ^ (yh >>> 6)) >>> 0;
    const s1l = (((yl >>> 19) | (yh << 13)) ^ ((yh >>> 29) | (yl << 3)) ^ ((yl >>> 6) | (yh << 26))) >>> 0;
    const loSum = s1l + wLo[idx - 7] + s0l + wLo[idx - 16];
    const carry = Math.floor(loSum / 4294967296);
    wLo.push(loSum >>> 0);
    wHi.push((s1h + wHi[idx - 7] + s0h + wHi[idx - 16] + carry) >>> 0);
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
  for (let t = 0; t < 80; t++) {
    const S1h = (((eh >>> 14) | (el << 18)) ^ ((eh >>> 18) | (el << 14)) ^ ((el >>> 9) | (eh << 23))) >>> 0;
    const S1l = (((el >>> 14) | (eh << 18)) ^ ((el >>> 18) | (eh << 14)) ^ ((eh >>> 9) | (el << 23))) >>> 0;
    const chh = ((eh & fh) ^ ((~eh >>> 0) & gh)) >>> 0;
    const chl = ((el & fl) ^ ((~el >>> 0) & gl)) >>> 0;
    const t1lSum = hl + S1l + chl + K512_LO[t] + wLo[t];
    const t1l = t1lSum >>> 0;
    const t1h = (hh + S1h + chh + K512_HI[t] + wHi[t] + Math.floor(t1lSum / 4294967296)) >>> 0;
    const S0h = (((ah >>> 28) | (al << 4)) ^ ((al >>> 2) | (ah << 30)) ^ ((al >>> 7) | (ah << 25))) >>> 0;
    const S0l = (((al >>> 28) | (ah << 4)) ^ ((ah >>> 2) | (al << 30)) ^ ((ah >>> 7) | (al << 25))) >>> 0;
    const majh = ((ah & bh) ^ (ah & ch) ^ (bh & ch)) >>> 0;
    const majl = ((al & bl) ^ (al & cl) ^ (bl & cl)) >>> 0;
    const t2lSum = S0l + majl;
    const t2l = t2lSum >>> 0;
    const t2h = (S0h + majh + Math.floor(t2lSum / 4294967296)) >>> 0;
    const newElSum = dl + t1l;
    const newAlSum = t1l + t2l;
    hh = gh;
    hl = gl;
    gh = fh;
    gl = fl;
    fh = eh;
    fl = el;
    el = newElSum >>> 0;
    eh = (dh + t1h + Math.floor(newElSum / 4294967296)) >>> 0;
    dh = ch;
    dl = cl;
    ch = bh;
    cl = bl;
    bh = ah;
    bl = al;
    al = newAlSum >>> 0;
    ah = (t1h + t2h + Math.floor(newAlSum / 4294967296)) >>> 0;
  }
  const addH: number[] = [ah, bh, ch, dh, eh, fh, gh, hh];
  const addL: number[] = [al, bl, cl, dl, el, fl, gl, hl];
  const outHi: number[] = [];
  const outLo: number[] = [];
  for (let i = 0; i < 8; i++) {
    const s = stLo[i] + addL[i];
    outLo.push(s >>> 0);
    outHi.push((stHi[i] + addH[i] + Math.floor(s / 4294967296)) >>> 0);
  }
  return { hi: outHi, lo: outLo };
}

export function sha512Core(msg: Uint8Array): Uint8Array {
  const p = sha512Pad(msg);
  let stHi: readonly number[] = H512_HI;
  let stLo: readonly number[] = H512_LO;
  const blocks = Math.floor(p.length / 128);
  for (let k = 0; k < blocks; k++) {
    const nxt = sha512Compress(stHi, stLo, sliceBytes(p, 128 * k, 128 * k + 128));
    stHi = nxt.hi;
    stLo = nxt.lo;
  }
  const chunks: Uint8Array[] = [];
  for (let i = 0; i < 8; i++) {
    const h = stHi[i];
    const l = stLo[i];
    chunks.push(bytesFromNumbers([
      (h >>> 24) & 255, (h >>> 16) & 255, (h >>> 8) & 255, h & 255,
      (l >>> 24) & 255, (l >>> 16) & 255, (l >>> 8) & 255, l & 255,
    ]));
  }
  return concat(chunks);
}

export function keccakRound(hi: readonly number[], lo: readonly number[], r: number): U64State {
  const cHi: number[] = [];
  const cLo: number[] = [];
  for (let x = 0; x < 5; x++) {
    cHi.push((hi[x] ^ hi[x + 5] ^ hi[x + 10] ^ hi[x + 15] ^ hi[x + 20]) >>> 0);
    cLo.push((lo[x] ^ lo[x + 5] ^ lo[x + 10] ^ lo[x + 15] ^ lo[x + 20]) >>> 0);
  }
  const dHi: number[] = [];
  const dLo: number[] = [];
  for (let x = 0; x < 5; x++) {
    const x4 = (x + 4) % 5;
    const x1 = (x + 1) % 5;
    dHi.push((cHi[x4] ^ ((cHi[x1] << 1) | (cLo[x1] >>> 31))) >>> 0);
    dLo.push((cLo[x4] ^ ((cLo[x1] << 1) | (cHi[x1] >>> 31))) >>> 0);
  }
  const bHi: number[] = [];
  const bLo: number[] = [];
  for (let i = 0; i < 25; i++) {
    const x = i % 5;
    const y = Math.floor(i / 5);
    const src = ((x + 3 * y) % 5) + 5 * x;
    const th = (hi[src] ^ dHi[src % 5]) >>> 0;
    const tl = (lo[src] ^ dLo[src % 5]) >>> 0;
    const rot = KECCAK_ROT[src];
    if (rot === 0) {
      bHi.push(th);
      bLo.push(tl);
    } else {
      if (rot < 32) {
        bHi.push(((th << rot) | (tl >>> (32 - rot))) >>> 0);
        bLo.push(((tl << rot) | (th >>> (32 - rot))) >>> 0);
      } else {
        const s = rot - 32;
        bHi.push(((tl << s) | (th >>> (32 - s))) >>> 0);
        bLo.push(((th << s) | (tl >>> (32 - s))) >>> 0);
      }
    }
  }
  const nHi: number[] = [];
  const nLo: number[] = [];
  for (let i = 0; i < 25; i++) {
    const row = Math.floor(i / 5) * 5;
    const i1 = row + ((i + 1) % 5);
    const i2 = row + ((i + 2) % 5);
    const vh = (bHi[i] ^ ((~bHi[i1] >>> 0) & bHi[i2])) >>> 0;
    const vl = (bLo[i] ^ ((~bLo[i1] >>> 0) & bLo[i2])) >>> 0;
    if (i === 0) {
      nHi.push((vh ^ KECCAK_RC_HI[r]) >>> 0);
      nLo.push((vl ^ KECCAK_RC_LO[r]) >>> 0);
    } else {
      nHi.push(vh);
      nLo.push(vl);
    }
  }
  return { hi: nHi, lo: nLo };
}

export function keccakPermute(aHi: readonly number[], aLo: readonly number[]): U64State {
  let hi: readonly number[] = aHi;
  let lo: readonly number[] = aLo;
  for (let r = 0; r < 24; r++) {
    const nxt = keccakRound(hi, lo, r);
    hi = nxt.hi;
    lo = nxt.lo;
  }
  return { hi, lo };
}

export function keccakAbsorbBlock(hi: readonly number[], lo: readonly number[], block: Uint8Array): U64State {
  const xHi: number[] = [];
  const xLo: number[] = [];
  for (let lane = 0; lane < 25; lane++) {
    if (lane < 17) {
      const j = lane * 8;
      const wl = (block[j] | (block[j + 1] << 8) | (block[j + 2] << 16) | (block[j + 3] << 24)) >>> 0;
      const wh = (block[j + 4] | (block[j + 5] << 8) | (block[j + 6] << 16) | (block[j + 7] << 24)) >>> 0;
      xHi.push((hi[lane] ^ wh) >>> 0);
      xLo.push((lo[lane] ^ wl) >>> 0);
    } else {
      xHi.push(hi[lane]);
      xLo.push(lo[lane]);
    }
  }
  return keccakPermute(xHi, xLo);
}

export function shake256Core(msg: Uint8Array, outLen: number): Uint8Array {
  const initHi: number[] = [];
  const initLo: number[] = [];
  for (let i = 0; i < 25; i++) {
    initHi.push(0);
    initLo.push(0);
  }
  let hi: readonly number[] = initHi;
  let lo: readonly number[] = initLo;
  const fullBlocks = Math.floor(msg.length / 136);
  for (let b = 0; b < fullBlocks; b++) {
    const nxt = keccakAbsorbBlock(hi, lo, sliceBytes(msg, b * 136, b * 136 + 136));
    hi = nxt.hi;
    lo = nxt.lo;
  }
  const rem = msg.length - fullBlocks * 136;
  const tailNums: number[] = [];
  for (let i = 0; i < 136; i++) {
    const base = i < rem ? msg[fullBlocks * 136 + i] : 0;
    const withDomain = i === rem ? base ^ 0x1f : base;
    const withFinal = i === 135 ? withDomain ^ 0x80 : withDomain;
    tailNums.push(withFinal);
  }
  const fin = keccakAbsorbBlock(hi, lo, bytesFromNumbers(tailNums));
  hi = fin.hi;
  lo = fin.lo;
  const outNums: number[] = [];
  let pos = 0;
  for (let i = 0; i < outLen; i++) {
    if (pos === 136) {
      const nxt = keccakPermute(hi, lo);
      hi = nxt.hi;
      lo = nxt.lo;
      pos = 0;
    }
    const lane = Math.floor(pos / 8);
    const bi = pos % 8;
    const word = bi < 4 ? lo[lane] : hi[lane];
    outNums.push((word >>> ((bi % 4) * 8)) & 255);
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
    diff = (diff | (a[i] ^ b[i])) >>> 0;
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
