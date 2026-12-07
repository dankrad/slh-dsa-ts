import CoreTS.Semantics

/-! Auto-generated from src/params.ts by formal/extract/extract-core.mjs. Do not edit by hand. -/

namespace Generated.Params
open CoreTS

def buildParameters (name : String) (family : HashFamily) (n : Nat) (h : Nat) (d : Nat) (a : Nat) (k : Nat) (m : Nat) : TSM (Parameters) := do
  let lgw : Nat := 4
  let __t1 ← tsShl32 1 lgw
  let w : Nat := __t1
  let __div2 ← tsDivFloor h d
  let hp : Nat := __div2
  let __t3 ← tsMul 8 n
  let __t4 ← tsAdd __t3 lgw
  let __t5 ← tsSub __t4 1
  let __div6 ← tsDivFloor __t5 lgw
  let len1 : Nat := __div6
  let __t7 ← tsSub w 1
  let __t8 ← tsMul len1 __t7
  let __clz9 ← tsClz32 __t8
  let __t10 ← tsSub 31 __clz9
  let __div11 ← tsDivFloor __t10 lgw
  let __t12 ← tsAdd __div11 1
  let len2 : Nat := __t12
  let __t13 ← tsAdd len1 len2
  let len : Nat := __t13
  let __t14 ← tsMul k a
  let __t15 ← tsAdd __t14 7
  let __div16 ← tsDivFloor __t15 8
  let mdBytes : Nat := __div16
  let __t17 ← tsSub h hp
  let __t18 ← tsAdd __t17 7
  let __div19 ← tsDivFloor __t18 8
  let treeBytes : Nat := __div19
  let __t20 ← tsAdd hp 7
  let __div21 ← tsDivFloor __t20 8
  let leafBytes : Nat := __div21
  let __t22 ← tsAdd 1 a
  let __t23 ← tsMul k __t22
  let __t24 ← tsMul __t23 n
  let forsSignatureBytes : Nat := __t24
  let __t25 ← tsAdd len hp
  let __t26 ← tsMul __t25 n
  let xmssSignatureBytes : Nat := __t26
  let __t27 ← tsAdd 1 a
  let __t28 ← tsMul k __t27
  let __t29 ← tsAdd 1 __t28
  let __t30 ← tsAdd __t29 h
  let __t31 ← tsMul d len
  let __t32 ← tsAdd __t30 __t31
  let __t33 ← tsMul __t32 n
  let signatureBytes : Nat := __t33
  let __t34 ← tsMul 2 n
  let publicKeyBytes : Nat := __t34
  let __t35 ← tsMul 4 n
  let secretKeyBytes : Nat := __t35
  pure ({ name := name, family := family, n := n, h := h, d := d, hp := hp, a := a, k := k, lgw := lgw, w := w, m := m, len1 := len1, len2 := len2, len := len, mdBytes := mdBytes, treeBytes := treeBytes, leafBytes := leafBytes, forsSignatureBytes := forsSignatureBytes, xmssSignatureBytes := xmssSignatureBytes, signatureBytes := signatureBytes, publicKeyBytes := publicKeyBytes, secretKeyBytes := secretKeyBytes } : Parameters)

def SLH_DSA_SHA2_128S : TSM Parameters := do
  let __r1 ← buildParameters "SLH-DSA-SHA2-128s" HashFamily.sha2 16 63 7 12 14 30
  pure __r1

def SLH_DSA_SHA2_128F : TSM Parameters := do
  let __r1 ← buildParameters "SLH-DSA-SHA2-128f" HashFamily.sha2 16 66 22 6 33 34
  pure __r1

def SLH_DSA_SHA2_192S : TSM Parameters := do
  let __r1 ← buildParameters "SLH-DSA-SHA2-192s" HashFamily.sha2 24 63 7 14 17 39
  pure __r1

def SLH_DSA_SHA2_192F : TSM Parameters := do
  let __r1 ← buildParameters "SLH-DSA-SHA2-192f" HashFamily.sha2 24 66 22 8 33 42
  pure __r1

def SLH_DSA_SHA2_256S : TSM Parameters := do
  let __r1 ← buildParameters "SLH-DSA-SHA2-256s" HashFamily.sha2 32 64 8 14 22 47
  pure __r1

def SLH_DSA_SHA2_256F : TSM Parameters := do
  let __r1 ← buildParameters "SLH-DSA-SHA2-256f" HashFamily.sha2 32 68 17 9 35 49
  pure __r1

def SLH_DSA_SHAKE_128S : TSM Parameters := do
  let __r1 ← buildParameters "SLH-DSA-SHAKE-128s" HashFamily.shake 16 63 7 12 14 30
  pure __r1

def SLH_DSA_SHAKE_128F : TSM Parameters := do
  let __r1 ← buildParameters "SLH-DSA-SHAKE-128f" HashFamily.shake 16 66 22 6 33 34
  pure __r1

def SLH_DSA_SHAKE_192S : TSM Parameters := do
  let __r1 ← buildParameters "SLH-DSA-SHAKE-192s" HashFamily.shake 24 63 7 14 17 39
  pure __r1

def SLH_DSA_SHAKE_192F : TSM Parameters := do
  let __r1 ← buildParameters "SLH-DSA-SHAKE-192f" HashFamily.shake 24 66 22 8 33 42
  pure __r1

def SLH_DSA_SHAKE_256S : TSM Parameters := do
  let __r1 ← buildParameters "SLH-DSA-SHAKE-256s" HashFamily.shake 32 64 8 14 22 47
  pure __r1

def SLH_DSA_SHAKE_256F : TSM Parameters := do
  let __r1 ← buildParameters "SLH-DSA-SHAKE-256f" HashFamily.shake 32 68 17 9 35 49
  pure __r1

end Generated.Params
