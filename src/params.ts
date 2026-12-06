/** FIPS 205 Table 2 parameter sets (pure SLH-DSA variants). */

export type HashFamily = 'SHA2' | 'SHAKE';

export type ParameterName =
  | 'SLH-DSA-SHA2-128s' | 'SLH-DSA-SHA2-128f'
  | 'SLH-DSA-SHA2-192s' | 'SLH-DSA-SHA2-192f'
  | 'SLH-DSA-SHA2-256s' | 'SLH-DSA-SHA2-256f'
  | 'SLH-DSA-SHAKE-128s' | 'SLH-DSA-SHAKE-128f'
  | 'SLH-DSA-SHAKE-192s' | 'SLH-DSA-SHAKE-192f'
  | 'SLH-DSA-SHAKE-256s' | 'SLH-DSA-SHAKE-256f';

export interface Parameters {
  readonly name: ParameterName;
  readonly family: HashFamily;
  readonly n: number;
  readonly h: number;
  readonly d: number;
  readonly hp: number;
  readonly a: number;
  readonly k: number;
  readonly lgw: number;
  readonly w: number;
  readonly m: number;
  readonly len1: number;
  readonly len2: number;
  readonly len: number;
  readonly mdBytes: number;
  readonly treeBytes: number;
  readonly leafBytes: number;
  readonly forsSignatureBytes: number;
  readonly xmssSignatureBytes: number;
  readonly signatureBytes: number;
  readonly publicKeyBytes: number;
  readonly secretKeyBytes: number;
}

export function buildParameters(
  name: ParameterName,
  family: HashFamily,
  n: number,
  h: number,
  d: number,
  a: number,
  k: number,
  m: number,
): Parameters {
  const lgw = 4;
  const w = 1 << lgw;
  const hp = Math.floor(h / d);
  const len1 = Math.floor((8 * n + lgw - 1) / lgw);
  const len2 = Math.floor((31 - Math.clz32(len1 * (w - 1))) / lgw) + 1;
  const len = len1 + len2;
  const mdBytes = Math.floor((k * a + 7) / 8);
  const treeBytes = Math.floor((h - hp + 7) / 8);
  const leafBytes = Math.floor((hp + 7) / 8);
  const forsSignatureBytes = k * (1 + a) * n;
  const xmssSignatureBytes = (len + hp) * n;
  const signatureBytes = (1 + k * (1 + a) + h + d * len) * n;
  const publicKeyBytes = 2 * n;
  const secretKeyBytes = 4 * n;
  return {
    name,
    family,
    n,
    h,
    d,
    hp,
    a,
    k,
    lgw,
    w,
    m,
    len1,
    len2,
    len,
    mdBytes,
    treeBytes,
    leafBytes,
    forsSignatureBytes,
    xmssSignatureBytes,
    signatureBytes,
    publicKeyBytes,
    secretKeyBytes,
  };
}

export const SLH_DSA_SHA2_128S: Parameters = Object.freeze(
  buildParameters('SLH-DSA-SHA2-128s', 'SHA2', 16, 63, 7, 12, 14, 30),
);
export const SLH_DSA_SHA2_128F: Parameters = Object.freeze(
  buildParameters('SLH-DSA-SHA2-128f', 'SHA2', 16, 66, 22, 6, 33, 34),
);
export const SLH_DSA_SHA2_192S: Parameters = Object.freeze(
  buildParameters('SLH-DSA-SHA2-192s', 'SHA2', 24, 63, 7, 14, 17, 39),
);
export const SLH_DSA_SHA2_192F: Parameters = Object.freeze(
  buildParameters('SLH-DSA-SHA2-192f', 'SHA2', 24, 66, 22, 8, 33, 42),
);
export const SLH_DSA_SHA2_256S: Parameters = Object.freeze(
  buildParameters('SLH-DSA-SHA2-256s', 'SHA2', 32, 64, 8, 14, 22, 47),
);
export const SLH_DSA_SHA2_256F: Parameters = Object.freeze(
  buildParameters('SLH-DSA-SHA2-256f', 'SHA2', 32, 68, 17, 9, 35, 49),
);
export const SLH_DSA_SHAKE_128S: Parameters = Object.freeze(
  buildParameters('SLH-DSA-SHAKE-128s', 'SHAKE', 16, 63, 7, 12, 14, 30),
);
export const SLH_DSA_SHAKE_128F: Parameters = Object.freeze(
  buildParameters('SLH-DSA-SHAKE-128f', 'SHAKE', 16, 66, 22, 6, 33, 34),
);
export const SLH_DSA_SHAKE_192S: Parameters = Object.freeze(
  buildParameters('SLH-DSA-SHAKE-192s', 'SHAKE', 24, 63, 7, 14, 17, 39),
);
export const SLH_DSA_SHAKE_192F: Parameters = Object.freeze(
  buildParameters('SLH-DSA-SHAKE-192f', 'SHAKE', 24, 66, 22, 8, 33, 42),
);
export const SLH_DSA_SHAKE_256S: Parameters = Object.freeze(
  buildParameters('SLH-DSA-SHAKE-256s', 'SHAKE', 32, 64, 8, 14, 22, 47),
);
export const SLH_DSA_SHAKE_256F: Parameters = Object.freeze(
  buildParameters('SLH-DSA-SHAKE-256f', 'SHAKE', 32, 68, 17, 9, 35, 49),
);

export const PARAMETER_NAMES: readonly ParameterName[] = Object.freeze([
  'SLH-DSA-SHA2-128s',
  'SLH-DSA-SHA2-128f',
  'SLH-DSA-SHA2-192s',
  'SLH-DSA-SHA2-192f',
  'SLH-DSA-SHA2-256s',
  'SLH-DSA-SHA2-256f',
  'SLH-DSA-SHAKE-128s',
  'SLH-DSA-SHAKE-128f',
  'SLH-DSA-SHAKE-192s',
  'SLH-DSA-SHAKE-192f',
  'SLH-DSA-SHAKE-256s',
  'SLH-DSA-SHAKE-256f',
]);

export const PARAMETERS: Readonly<Record<ParameterName, Parameters>> = Object.freeze({
  'SLH-DSA-SHA2-128s': SLH_DSA_SHA2_128S,
  'SLH-DSA-SHA2-128f': SLH_DSA_SHA2_128F,
  'SLH-DSA-SHA2-192s': SLH_DSA_SHA2_192S,
  'SLH-DSA-SHA2-192f': SLH_DSA_SHA2_192F,
  'SLH-DSA-SHA2-256s': SLH_DSA_SHA2_256S,
  'SLH-DSA-SHA2-256f': SLH_DSA_SHA2_256F,
  'SLH-DSA-SHAKE-128s': SLH_DSA_SHAKE_128S,
  'SLH-DSA-SHAKE-128f': SLH_DSA_SHAKE_128F,
  'SLH-DSA-SHAKE-192s': SLH_DSA_SHAKE_192S,
  'SLH-DSA-SHAKE-192f': SLH_DSA_SHAKE_192F,
  'SLH-DSA-SHAKE-256s': SLH_DSA_SHAKE_256S,
  'SLH-DSA-SHAKE-256f': SLH_DSA_SHAKE_256F,
});

export function getParameters(name: ParameterName): Parameters {
  if (!Object.hasOwn(PARAMETERS, name)) {
    throw new RangeError(`Unknown SLH-DSA parameter set: ${String(name)}`);
  }
  return PARAMETERS[name];
}
