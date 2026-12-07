/** Minimal primitive byte helpers for the CoreTS subset. */

export function concat(parts: readonly Uint8Array[]): Uint8Array {
  let total = 0;
  for (let i = 0; i < parts.length; i++) {
    total += parts[i].length;
  }
  const out = new Uint8Array(total);
  let offset = 0;
  for (let i = 0; i < parts.length; i++) {
    out.set(parts[i], offset);
    offset += parts[i].length;
  }
  return out;
}

export function zeroBytes(len: number): Uint8Array {
  return new Uint8Array(len);
}

export function sliceBytes(bytes: Uint8Array, start: number, end: number): Uint8Array {
  return bytes.slice(start, end);
}

export function bytesFromNumbers(nums: readonly number[]): Uint8Array {
  return Uint8Array.from(nums);
}

export function concatNums(a: readonly number[], b: readonly number[]): number[] {
  return [...a, ...b];
}
