import CoreTS.Semantics

/-! Auto-generated from src/core.ts by formal/extract/extract-core.mjs. Do not edit by hand. -/

set_option linter.unusedVariables false
namespace Generated.Core
open CoreTS

def WOTS_HASH : Nat := 0
def WOTS_PK : Nat := 1
def TREE : Nat := 2
def FORS_TREE : Nat := 3
def FORS_ROOTS : Nat := 4
def WOTS_PRF : Nat := 5
def FORS_PRF : Nat := 6

def toByteBig (value : Nat) (len : Nat) : TSM (Bytes) := do
  let out : List Nat := []
  let out ← tsMapRange len (fun i => do
    let __t1 ← tsSub len 1
    let __t2 ← tsSub __t1 i
    let __t3 ← tsMul __t2 8
    let __r4 ← tsBigOfNum __t3
    let shift : Nat := __r4
    let __t5 ← tsBigShr value shift
    let __t6 ← tsBigBitAnd __t5 255
    let __r7 ← tsNumOfBig __t6
    pure __r7)
  let __r8 ← tsBytesFromNums out
  pure __r8

def toByte (value : Nat) (len : Nat) : TSM (Bytes) := do
  let __r1 ← tsBigOfNum value
  let __r2 ← toByteBig __r1 len
  pure __r2

def toInt (bytes : Bytes) : TSM (Nat) := do
  let value : Nat := 0
  let __len1 ← tsBytesLen bytes
  let value ← tsForRange __len1 value (fun value i => do
    let __t2 ← tsBigShl value 8
    let __el3 ← tsBytesGet bytes i
    let __r4 ← tsBigOfNum __el3
    let __t5 ← tsBigBitOr __t2 __r4
    let value := __t5
    pure value)
  pure value

def base2b (bytes : Bytes) (b : Nat) (count : Nat) : TSM (List Nat) := do
  let digits : List Nat := []
  let inp : Nat := 0
  let bits : Nat := 0
  let total : Nat := 0
  let __t1 ← tsShl32 1 b
  let __t2 ← tsSub __t1 1
  let mask : Nat := __t2
  let (total, inp, bits, digits) ← tsForRange count (total, inp, bits, digits) (fun (total, inp, bits, digits) i => do
    let (inp, bits, total) ← tsWhileFill bytes b inp bits total
    let __t3 ← tsSub bits b
    let bits := __t3
    let __t4 ← tsUshr32 total bits
    let __t5 ← tsBitAnd32 __t4 mask
    let digits := digits ++ [__t5]
    let __t6 ← tsShl32 1 bits
    let __t7 ← tsSub __t6 1
    let __t8 ← tsBitAnd32 total __t7
    let total := __t8
    pure (total, inp, bits, digits))
  pure digits

def block (p : Parameters) (bytes : Bytes) (index : Nat) : TSM (Bytes) := do
  let __t1 ← tsMul index p.n
  let start : Nat := __t1
  let __t2 ← tsAdd start p.n
  let __r3 ← tsBytesSlice bytes start __t2
  pure __r3

def zeroAdrs : TSM (Adrs) := do
  pure ({ layer := 0, tree := 0, typ := 0, keypair := 0, word2 := 0, word3 := 0 } : Adrs)

def setTypeAndClear (adrs : Adrs) (typ : Nat) : TSM (Adrs) := do
  pure ({ layer := adrs.layer, tree := adrs.tree, typ := typ, keypair := 0, word2 := 0, word3 := 0 } : Adrs)

def withLayerTree (layer : Nat) (tree : Nat) : TSM (Adrs) := do
  pure ({ layer := layer, tree := tree, typ := 0, keypair := 0, word2 := 0, word3 := 0 } : Adrs)

def withKeypair (adrs : Adrs) (keypair : Nat) : TSM (Adrs) := do
  pure ({ layer := adrs.layer, tree := adrs.tree, typ := adrs.typ, keypair := keypair, word2 := adrs.word2, word3 := adrs.word3 } : Adrs)

def withWord2 (adrs : Adrs) (word2 : Nat) : TSM (Adrs) := do
  pure ({ layer := adrs.layer, tree := adrs.tree, typ := adrs.typ, keypair := adrs.keypair, word2 := word2, word3 := adrs.word3 } : Adrs)

def withWord3 (adrs : Adrs) (word3 : Nat) : TSM (Adrs) := do
  pure ({ layer := adrs.layer, tree := adrs.tree, typ := adrs.typ, keypair := adrs.keypair, word2 := adrs.word2, word3 := word3 } : Adrs)

def encodeAdrs (adrs : Adrs) : TSM (Bytes) := do
  let __r1 ← toByte adrs.layer 4
  let __r2 ← toByteBig adrs.tree 12
  let __r3 ← toByte adrs.typ 4
  let __r4 ← toByte adrs.keypair 4
  let __r5 ← toByte adrs.word2 4
  let __r6 ← toByte adrs.word3 4
  let __r7 ← tsBytesConcat [__r1, __r2, __r3, __r4, __r5, __r6]
  pure __r7

def encodeAdrsCompressed (adrs : Adrs) : TSM (Bytes) := do
  let __r1 ← toByte adrs.layer 1
  let __r2 ← toByteBig adrs.tree 8
  let __r3 ← toByte adrs.typ 1
  let __r4 ← toByte adrs.keypair 4
  let __r5 ← toByte adrs.word2 4
  let __r6 ← toByte adrs.word3 4
  let __r7 ← tsBytesConcat [__r1, __r2, __r3, __r4, __r5, __r6]
  pure __r7

def hashF (prim : Primitives) (p : Parameters) (pkSeed : Bytes) (adrs : Adrs) (msg : Bytes) : TSM (Bytes) := do
  if (p.family == HashFamily.shake) then do
    let __r1 ← encodeAdrs adrs
    let __r2 ← tsBytesConcat [pkSeed, __r1, msg]
    let __p3 := prim.shake256 __r2 p.n
    pure __p3
  else do
    let __t4 ← tsSub 64 p.n
    let __r5 ← tsZeroBytes __t4
    let __r6 ← encodeAdrsCompressed adrs
    let __r7 ← tsBytesConcat [pkSeed, __r5, __r6, msg]
    let __p8 := prim.sha256 __r7
    let full : Bytes := __p8
    let __r9 ← tsBytesSlice full 0 p.n
    pure __r9

def hashPRF (prim : Primitives) (p : Parameters) (pkSeed : Bytes) (skSeed : Bytes) (adrs : Adrs) : TSM (Bytes) := do
  if (p.family == HashFamily.shake) then do
    let __r1 ← encodeAdrs adrs
    let __r2 ← tsBytesConcat [pkSeed, __r1, skSeed]
    let __p3 := prim.shake256 __r2 p.n
    pure __p3
  else do
    let __t4 ← tsSub 64 p.n
    let __r5 ← tsZeroBytes __t4
    let __r6 ← encodeAdrsCompressed adrs
    let __r7 ← tsBytesConcat [pkSeed, __r5, __r6, skSeed]
    let __p8 := prim.sha256 __r7
    let full : Bytes := __p8
    let __r9 ← tsBytesSlice full 0 p.n
    pure __r9

def hashH (prim : Primitives) (p : Parameters) (pkSeed : Bytes) (adrs : Adrs) (msg : Bytes) : TSM (Bytes) := do
  if (p.family == HashFamily.shake) then do
    let __r1 ← encodeAdrs adrs
    let __r2 ← tsBytesConcat [pkSeed, __r1, msg]
    let __p3 := prim.shake256 __r2 p.n
    pure __p3
  else do
    if (p.n == 16) then do
      let __t4 ← tsSub 64 p.n
      let __r5 ← tsZeroBytes __t4
      let __r6 ← encodeAdrsCompressed adrs
      let __r7 ← tsBytesConcat [pkSeed, __r5, __r6, msg]
      let __p8 := prim.sha256 __r7
      let full : Bytes := __p8
      let __r9 ← tsBytesSlice full 0 p.n
      pure __r9
    else do
      let __t10 ← tsSub 128 p.n
      let __r11 ← tsZeroBytes __t10
      let __r12 ← encodeAdrsCompressed adrs
      let __r13 ← tsBytesConcat [pkSeed, __r11, __r12, msg]
      let __p14 := prim.sha512 __r13
      let full : Bytes := __p14
      let __r15 ← tsBytesSlice full 0 p.n
      pure __r15

def hashT (prim : Primitives) (p : Parameters) (pkSeed : Bytes) (adrs : Adrs) (msg : Bytes) : TSM (Bytes) := do
  if (p.family == HashFamily.shake) then do
    let __r1 ← encodeAdrs adrs
    let __r2 ← tsBytesConcat [pkSeed, __r1, msg]
    let __p3 := prim.shake256 __r2 p.n
    pure __p3
  else do
    if (p.n == 16) then do
      let __t4 ← tsSub 64 p.n
      let __r5 ← tsZeroBytes __t4
      let __r6 ← encodeAdrsCompressed adrs
      let __r7 ← tsBytesConcat [pkSeed, __r5, __r6, msg]
      let __p8 := prim.sha256 __r7
      let full : Bytes := __p8
      let __r9 ← tsBytesSlice full 0 p.n
      pure __r9
    else do
      let __t10 ← tsSub 128 p.n
      let __r11 ← tsZeroBytes __t10
      let __r12 ← encodeAdrsCompressed adrs
      let __r13 ← tsBytesConcat [pkSeed, __r11, __r12, msg]
      let __p14 := prim.sha512 __r13
      let full : Bytes := __p14
      let __r15 ← tsBytesSlice full 0 p.n
      pure __r15

def hashPRFmsg (prim : Primitives) (p : Parameters) (skPrf : Bytes) (optRand : Bytes) (msg : Bytes) : TSM (Bytes) := do
  if (p.family == HashFamily.shake) then do
    let __r1 ← tsBytesConcat [skPrf, optRand, msg]
    let __p2 := prim.shake256 __r1 p.n
    pure __p2
  else do
    if (p.n == 16) then do
      let __r3 ← tsBytesConcat [optRand, msg]
      let __p4 := prim.hmacSha256 skPrf __r3
      let full : Bytes := __p4
      let __r5 ← tsBytesSlice full 0 p.n
      pure __r5
    else do
      let __r6 ← tsBytesConcat [optRand, msg]
      let __p7 := prim.hmacSha512 skPrf __r6
      let full : Bytes := __p7
      let __r8 ← tsBytesSlice full 0 p.n
      pure __r8

def mgf1Sha256 (prim : Primitives) (seed : Bytes) (outLen : Nat) : TSM (Bytes) := do
  let __t1 ← tsAdd outLen 31
  let __div2 ← tsDivFloor __t1 32
  let blocks : Nat := __div2
  let chunks : List Bytes := []
  let chunks ← tsMapRange blocks (fun c => do
    let __r3 ← toByte c 4
    let __r4 ← tsBytesConcat [seed, __r3]
    let __p5 := prim.sha256 __r4
    pure __p5)
  let __r6 ← tsBytesConcat chunks
  let __r7 ← tsBytesSlice __r6 0 outLen
  pure __r7

def mgf1Sha512 (prim : Primitives) (seed : Bytes) (outLen : Nat) : TSM (Bytes) := do
  let __t1 ← tsAdd outLen 63
  let __div2 ← tsDivFloor __t1 64
  let blocks : Nat := __div2
  let chunks : List Bytes := []
  let chunks ← tsMapRange blocks (fun c => do
    let __r3 ← toByte c 4
    let __r4 ← tsBytesConcat [seed, __r3]
    let __p5 := prim.sha512 __r4
    pure __p5)
  let __r6 ← tsBytesConcat chunks
  let __r7 ← tsBytesSlice __r6 0 outLen
  pure __r7

def hashHmsg (prim : Primitives) (p : Parameters) (r : Bytes) (pkSeed : Bytes) (pkRoot : Bytes) (msg : Bytes) : TSM (Bytes) := do
  if (p.family == HashFamily.shake) then do
    let __r1 ← tsBytesConcat [r, pkSeed, pkRoot, msg]
    let __p2 := prim.shake256 __r1 p.m
    pure __p2
  else do
    if (p.n == 16) then do
      let __r3 ← tsBytesConcat [r, pkSeed, pkRoot, msg]
      let __p4 := prim.sha256 __r3
      let inner : Bytes := __p4
      let __r5 ← tsBytesConcat [r, pkSeed, inner]
      let __r6 ← mgf1Sha256 prim __r5 p.m
      pure __r6
    else do
      let __r7 ← tsBytesConcat [r, pkSeed, pkRoot, msg]
      let __p8 := prim.sha512 __r7
      let inner : Bytes := __p8
      let __r9 ← tsBytesConcat [r, pkSeed, inner]
      let __r10 ← mgf1Sha512 prim __r9 p.m
      pure __r10

def chain (prim : Primitives) (p : Parameters) (x : Bytes) (start : Nat) (steps : Nat) (pkSeed : Bytes) (adrs : Adrs) : TSM (Bytes) := do
  let tmp : Bytes := x
  let tmp ← tsForRange steps tmp (fun tmp j => do
    let __t1 ← tsAdd start j
    let __r2 ← withWord3 adrs __t1
    let __r3 ← hashF prim p pkSeed __r2 tmp
    let tmp := __r3
    pure tmp)
  pure tmp

def wotsDigits (p : Parameters) (msg : Bytes) : TSM (List Nat) := do
  let __r1 ← base2b msg p.lgw p.len1
  let digits : List Nat := __r1
  let csum : Nat := 0
  let csum ← tsForRange p.len1 csum (fun csum i => do
    let __t2 ← tsSub p.w 1
    let __el3 ← tsArrGet digits i
    let __t4 ← tsSub __t2 __el3
    let __t5 ← tsAdd csum __t4
    let csum := __t5
    pure csum)
  let __t6 ← tsMul p.len2 p.lgw
  let __t7 ← tsMod __t6 8
  let __t8 ← tsSub 8 __t7
  let __t9 ← tsMod __t8 8
  let shift : Nat := __t9
  let __t10 ← tsShl32 csum shift
  let shifted : Nat := __t10
  let __t11 ← tsMul p.len2 p.lgw
  let __t12 ← tsAdd __t11 7
  let __div13 ← tsDivFloor __t12 8
  let csumLen : Nat := __div13
  let __r14 ← toByte shifted csumLen
  let __r15 ← base2b __r14 p.lgw p.len2
  let csumDigits : List Nat := __r15
  let __r16 := digits ++ csumDigits
  pure __r16

def wotsSkAdrs (adrs : Adrs) : TSM (Adrs) := do
  let __r1 ← setTypeAndClear adrs WOTS_PRF
  let __r2 ← withKeypair __r1 adrs.keypair
  pure __r2

def wotsPkAdrs (adrs : Adrs) : TSM (Adrs) := do
  let __r1 ← setTypeAndClear adrs WOTS_PK
  let __r2 ← withKeypair __r1 adrs.keypair
  pure __r2

def wotsPkGen (prim : Primitives) (p : Parameters) (skSeed : Bytes) (pkSeed : Bytes) (adrs : Adrs) : TSM (Bytes) := do
  let __r1 ← wotsSkAdrs adrs
  let skBase : Adrs := __r1
  let chunks : List Bytes := []
  let chunks ← tsMapRange p.len (fun i => do
    let __r2 ← withWord2 skBase i
    let __r3 ← hashPRF prim p pkSeed skSeed __r2
    let sk : Bytes := __r3
    let __t4 ← tsSub p.w 1
    let __r5 ← withWord2 adrs i
    let __r6 ← chain prim p sk 0 __t4 pkSeed __r5
    pure __r6)
  let __r7 ← wotsPkAdrs adrs
  let __r8 ← tsBytesConcat chunks
  let __r9 ← hashT prim p pkSeed __r7 __r8
  pure __r9

def wotsSign (prim : Primitives) (p : Parameters) (msg : Bytes) (skSeed : Bytes) (pkSeed : Bytes) (adrs : Adrs) : TSM (Bytes) := do
  let __r1 ← wotsDigits p msg
  let digits : List Nat := __r1
  let __r2 ← wotsSkAdrs adrs
  let skBase : Adrs := __r2
  let chunks : List Bytes := []
  let chunks ← tsMapRange p.len (fun i => do
    let __r3 ← withWord2 skBase i
    let __r4 ← hashPRF prim p pkSeed skSeed __r3
    let sk : Bytes := __r4
    let __el5 ← tsArrGet digits i
    let __r6 ← withWord2 adrs i
    let __r7 ← chain prim p sk 0 __el5 pkSeed __r6
    pure __r7)
  let __r8 ← tsBytesConcat chunks
  pure __r8

def wotsPkFromSig (prim : Primitives) (p : Parameters) (sig : Bytes) (msg : Bytes) (pkSeed : Bytes) (adrs : Adrs) : TSM (Bytes) := do
  let __r1 ← wotsDigits p msg
  let digits : List Nat := __r1
  let chunks : List Bytes := []
  let chunks ← tsMapRange p.len (fun i => do
    let __el2 ← tsArrGet digits i
    let d : Nat := __el2
    let __r3 ← block p sig i
    let __t4 ← tsSub p.w 1
    let __t5 ← tsSub __t4 d
    let __r6 ← withWord2 adrs i
    let __r7 ← chain prim p __r3 d __t5 pkSeed __r6
    pure __r7)
  let __r8 ← wotsPkAdrs adrs
  let __r9 ← tsBytesConcat chunks
  let __r10 ← hashT prim p pkSeed __r8 __r9
  pure __r10

def xmssNode (prim : Primitives) (p : Parameters) (skSeed : Bytes) (index : Nat) (height : Nat) (pkSeed : Bytes) (adrs : Adrs) : TSM (Bytes) := do
  if (height == 0) then do
    let __r1 ← setTypeAndClear adrs WOTS_HASH
    let __r2 ← withKeypair __r1 index
    let __r3 ← wotsPkGen prim p skSeed pkSeed __r2
    pure __r3
  else match hsub : tsSub height 1 with
    | .error e => .error e
    | .ok __hPrev => do
      let __t4 ← tsMul 2 index
      let __r5 ← xmssNode prim p skSeed __t4 __hPrev pkSeed adrs
      let lnode : Bytes := __r5
      let __t6 ← tsMul 2 index
      let __t7 ← tsAdd __t6 1
      let __r8 ← xmssNode prim p skSeed __t7 __hPrev pkSeed adrs
      let rnode : Bytes := __r8
      let __r9 ← setTypeAndClear adrs TREE
      let __r10 ← withWord2 __r9 height
      let __r11 ← withWord3 __r10 index
      let treeAdrs : Adrs := __r11
      let __r12 ← tsBytesConcat [lnode, rnode]
      let __r13 ← hashH prim p pkSeed treeAdrs __r12
      pure __r13
termination_by height
decreasing_by all_goals (simp [tsSub] at hsub; split at hsub <;> cases hsub; omega)

def climb (prim : Primitives) (p : Parameters) (startNode : Bytes) (idx : Nat) (startTreeIdx : Nat) (auth : Bytes) (height : Nat) (pkSeed : Bytes) (adrs : Adrs) : TSM (Bytes) := do
  let node : Bytes := startNode
  let ti : Nat := startTreeIdx
  let (ti, node) ← tsForRange height (ti, node) (fun (ti, node) j => do
    let __r1 ← block p auth j
    let sibling : Bytes := __r1
    let __t2 ← tsUshr32 idx j
    let __t3 ← tsBitAnd32 __t2 1
    let (ti, node) ← if (__t3 == 0) then do
      let __div4 ← tsDivFloor ti 2
      let ti := __div4
      let __t5 ← tsAdd j 1
      let __r6 ← withWord2 adrs __t5
      let __r7 ← withWord3 __r6 ti
      let stepAdrs : Adrs := __r7
      let __r8 ← tsBytesConcat [node, sibling]
      let __r9 ← hashH prim p pkSeed stepAdrs __r8
      let node := __r9
      pure (ti, node)
    else do
      let __t10 ← tsSub ti 1
      let __div11 ← tsDivFloor __t10 2
      let ti := __div11
      let __t12 ← tsAdd j 1
      let __r13 ← withWord2 adrs __t12
      let __r14 ← withWord3 __r13 ti
      let stepAdrs : Adrs := __r14
      let __r15 ← tsBytesConcat [sibling, node]
      let __r16 ← hashH prim p pkSeed stepAdrs __r15
      let node := __r16
      pure (ti, node)
    pure (ti, node))
  pure node

def xmssSign (prim : Primitives) (p : Parameters) (msg : Bytes) (skSeed : Bytes) (idx : Nat) (pkSeed : Bytes) (adrs : Adrs) : TSM (Bytes) := do
  let authChunks : List Bytes := []
  let authChunks ← tsMapRange p.hp (fun j => do
    let __t1 ← tsUshr32 idx j
    let __t2 ← tsBitXor32 __t1 1
    let siblingIndex : Nat := __t2
    let __r3 ← xmssNode prim p skSeed siblingIndex j pkSeed adrs
    pure __r3)
  let __r4 ← setTypeAndClear adrs WOTS_HASH
  let __r5 ← withKeypair __r4 idx
  let __r6 ← wotsSign prim p msg skSeed pkSeed __r5
  let wsig : Bytes := __r6
  let __r7 ← tsBytesConcat authChunks
  let __r8 ← tsBytesConcat [wsig, __r7]
  pure __r8

def xmssPkFromSig (prim : Primitives) (p : Parameters) (idx : Nat) (sig : Bytes) (msg : Bytes) (pkSeed : Bytes) (adrs : Adrs) : TSM (Bytes) := do
  let __t1 ← tsMul p.len p.n
  let wsigLen : Nat := __t1
  let __r2 ← tsBytesSlice sig 0 wsigLen
  let wsig : Bytes := __r2
  let __t3 ← tsMul p.hp p.n
  let __t4 ← tsAdd wsigLen __t3
  let __r5 ← tsBytesSlice sig wsigLen __t4
  let auth : Bytes := __r5
  let __r6 ← setTypeAndClear adrs WOTS_HASH
  let __r7 ← withKeypair __r6 idx
  let __r8 ← wotsPkFromSig prim p wsig msg pkSeed __r7
  let node : Bytes := __r8
  let __r9 ← setTypeAndClear adrs TREE
  let __r10 ← climb prim p node idx idx auth p.hp pkSeed __r9
  pure __r10

def htSign (prim : Primitives) (p : Parameters) (msg : Bytes) (skSeed : Bytes) (pkSeed : Bytes) (idxTree : Nat) (idxLeaf : Nat) : TSM (Bytes) := do
  let root : Bytes := msg
  let tree : Nat := idxTree
  let leaf : Nat := idxLeaf
  let sigChunks : List Bytes := []
  let __r1 ← tsBigOfNum p.hp
  let hpBig : Nat := __r1
  let __t2 ← tsBigShl 1 hpBig
  let __t3 ← tsBigSub __t2 1
  let leafMask : Nat := __t3
  let (sigChunks, root, leaf, tree) ← tsForRange p.d (sigChunks, root, leaf, tree) (fun (sigChunks, root, leaf, tree) j => do
    let __r4 ← withLayerTree j tree
    let adrs : Adrs := __r4
    let __r5 ← xmssSign prim p root skSeed leaf pkSeed adrs
    let s : Bytes := __r5
    let sigChunks := sigChunks ++ [s]
    let __t6 ← tsAdd j 1
    let (root, leaf, tree) ← if (__t6 < p.d) then do
      let __r7 ← xmssPkFromSig prim p leaf s root pkSeed adrs
      let root := __r7
      let __t8 ← tsBigBitAnd tree leafMask
      let __r9 ← tsNumOfBig __t8
      let leaf := __r9
      let __t10 ← tsBigShr tree hpBig
      let tree := __t10
      pure (root, leaf, tree)
    else pure (root, leaf, tree)
    pure (sigChunks, root, leaf, tree))
  let __r11 ← tsBytesConcat sigChunks
  pure __r11

def htVerify (prim : Primitives) (p : Parameters) (msg : Bytes) (sig : Bytes) (pkSeed : Bytes) (idxTree : Nat) (idxLeaf : Nat) (pkRoot : Bytes) : TSM (Bool) := do
  let node : Bytes := msg
  let tree : Nat := idxTree
  let leaf : Nat := idxLeaf
  let __r1 ← tsBigOfNum p.hp
  let hpBig : Nat := __r1
  let __t2 ← tsBigShl 1 hpBig
  let __t3 ← tsBigSub __t2 1
  let leafMask : Nat := __t3
  let (node, leaf, tree) ← tsForRange p.d (node, leaf, tree) (fun (node, leaf, tree) j => do
    let __r4 ← withLayerTree j tree
    let adrs : Adrs := __r4
    let __t5 ← tsMul j p.xmssSignatureBytes
    let offset : Nat := __t5
    let __t6 ← tsAdd offset p.xmssSignatureBytes
    let __r7 ← tsBytesSlice sig offset __t6
    let s : Bytes := __r7
    let __r8 ← xmssPkFromSig prim p leaf s node pkSeed adrs
    let node := __r8
    let __t9 ← tsBigBitAnd tree leafMask
    let __r10 ← tsNumOfBig __t9
    let leaf := __r10
    let __t11 ← tsBigShr tree hpBig
    let tree := __t11
    pure (node, leaf, tree))
  let __p12 := prim.bytesEqual node pkRoot
  pure __p12

def forsSkGen (prim : Primitives) (p : Parameters) (skSeed : Bytes) (pkSeed : Bytes) (adrs : Adrs) (idx : Nat) : TSM (Bytes) := do
  let __r1 ← setTypeAndClear adrs FORS_PRF
  let __r2 ← withKeypair __r1 adrs.keypair
  let __r3 ← withWord3 __r2 idx
  let skAdrs : Adrs := __r3
  let __r4 ← hashPRF prim p pkSeed skSeed skAdrs
  pure __r4

def forsNode (prim : Primitives) (p : Parameters) (skSeed : Bytes) (index : Nat) (height : Nat) (pkSeed : Bytes) (adrs : Adrs) : TSM (Bytes) := do
  if (height == 0) then do
    let __r1 ← forsSkGen prim p skSeed pkSeed adrs index
    let sk : Bytes := __r1
    let __r2 ← withWord2 adrs 0
    let __r3 ← withWord3 __r2 index
    let __r4 ← hashF prim p pkSeed __r3 sk
    pure __r4
  else match hsub : tsSub height 1 with
    | .error e => .error e
    | .ok __hPrev => do
      let __t5 ← tsMul 2 index
      let __r6 ← forsNode prim p skSeed __t5 __hPrev pkSeed adrs
      let lnode : Bytes := __r6
      let __t7 ← tsMul 2 index
      let __t8 ← tsAdd __t7 1
      let __r9 ← forsNode prim p skSeed __t8 __hPrev pkSeed adrs
      let rnode : Bytes := __r9
      let __r10 ← withWord2 adrs height
      let __r11 ← withWord3 __r10 index
      let __r12 ← tsBytesConcat [lnode, rnode]
      let __r13 ← hashH prim p pkSeed __r11 __r12
      pure __r13
termination_by height
decreasing_by all_goals (simp [tsSub] at hsub; split at hsub <;> cases hsub; omega)

def forsSign (prim : Primitives) (p : Parameters) (md : Bytes) (skSeed : Bytes) (pkSeed : Bytes) (adrs : Adrs) : TSM (Bytes) := do
  let __r1 ← base2b md p.a p.k
  let indices : List Nat := __r1
  let treeChunks : List Bytes := []
  let treeChunks ← tsMapRange p.k (fun i => do
    let __el2 ← tsArrGet indices i
    let idx : Nat := __el2
    let __t3 ← tsShl32 i p.a
    let __t4 ← tsAdd __t3 idx
    let __r5 ← forsSkGen prim p skSeed pkSeed adrs __t4
    let secret : Bytes := __r5
    let authChunks : List Bytes := []
    let authChunks ← tsMapRange p.a (fun j => do
      let __t6 ← tsUshr32 idx j
      let __t7 ← tsBitXor32 __t6 1
      let sibling : Nat := __t7
      let __t8 ← tsSub p.a j
      let __t9 ← tsShl32 i __t8
      let __t10 ← tsAdd __t9 sibling
      let __r11 ← forsNode prim p skSeed __t10 j pkSeed adrs
      pure __r11)
    let __r12 ← tsBytesConcat authChunks
    let __r13 ← tsBytesConcat [secret, __r12]
    pure __r13)
  let __r14 ← tsBytesConcat treeChunks
  pure __r14

def forsPkFromSig (prim : Primitives) (p : Parameters) (sig : Bytes) (md : Bytes) (pkSeed : Bytes) (adrs : Adrs) : TSM (Bytes) := do
  let __r1 ← base2b md p.a p.k
  let indices : List Nat := __r1
  let rootChunks : List Bytes := []
  let rootChunks ← tsMapRange p.k (fun i => do
    let __el2 ← tsArrGet indices i
    let idx : Nat := __el2
    let __t3 ← tsAdd p.a 1
    let __t4 ← tsMul i __t3
    let __r5 ← block p sig __t4
    let sk : Bytes := __r5
    let __t6 ← tsShl32 i p.a
    let __t7 ← tsAdd __t6 idx
    let leaf : Nat := __t7
    let __r8 ← withWord2 adrs 0
    let __r9 ← withWord3 __r8 leaf
    let __r10 ← hashF prim p pkSeed __r9 sk
    let node : Bytes := __r10
    let __t11 ← tsAdd p.a 1
    let __t12 ← tsMul i __t11
    let __t13 ← tsAdd __t12 1
    let __t14 ← tsMul __t13 p.n
    let authStart : Nat := __t14
    let __t15 ← tsMul p.a p.n
    let __t16 ← tsAdd authStart __t15
    let __r17 ← tsBytesSlice sig authStart __t16
    let auth : Bytes := __r17
    let __r18 ← climb prim p node idx leaf auth p.a pkSeed adrs
    pure __r18)
  let __r19 ← setTypeAndClear adrs FORS_ROOTS
  let __r20 ← withKeypair __r19 adrs.keypair
  let rootsAdrs : Adrs := __r20
  let __r21 ← tsBytesConcat rootChunks
  let __r22 ← hashT prim p pkSeed rootsAdrs __r21
  pure __r22

def digestTree (p : Parameters) (digest : Bytes) : TSM (Nat) := do
  let __t1 ← tsAdd p.mdBytes p.treeBytes
  let __r2 ← tsBytesSlice digest p.mdBytes __t1
  let __r3 ← toInt __r2
  let raw : Nat := __r3
  let __t4 ← tsSub p.h p.hp
  let __r5 ← tsBigOfNum __t4
  let __t6 ← tsBigShl 1 __r5
  let __t7 ← tsBigSub __t6 1
  let mask : Nat := __t7
  let __t8 ← tsBigBitAnd raw mask
  pure __t8

def digestLeaf (p : Parameters) (digest : Bytes) : TSM (Nat) := do
  let __t1 ← tsAdd p.mdBytes p.treeBytes
  let start : Nat := __t1
  let __t2 ← tsAdd start p.leafBytes
  let __r3 ← tsBytesSlice digest start __t2
  let __r4 ← toInt __r3
  let raw : Nat := __r4
  let __r5 ← tsBigOfNum p.hp
  let __t6 ← tsBigShl 1 __r5
  let __t7 ← tsBigSub __t6 1
  let mask : Nat := __t7
  let __t8 ← tsBigBitAnd raw mask
  let __r9 ← tsNumOfBig __t8
  pure __r9

def keygenInternalCore (prim : Primitives) (p : Parameters) (skSeed : Bytes) (skPrf : Bytes) (pkSeed : Bytes) : TSM (CoreKeyPair) := do
  let __t1 ← tsSub p.d 1
  let __r2 ← withLayerTree __t1 0
  let adrs : Adrs := __r2
  let __r3 ← xmssNode prim p skSeed 0 p.hp pkSeed adrs
  let pkRoot : Bytes := __r3
  let __r4 ← tsBytesConcat [skSeed, skPrf, pkSeed, pkRoot]
  let __r5 ← tsBytesConcat [pkSeed, pkRoot]
  pure ({ secretKey := __r4, publicKey := __r5 } : CoreKeyPair)

def signInternalCore (prim : Primitives) (p : Parameters) (msg : Bytes) (sk : Bytes) (addrnd : Bytes) : TSM (Bytes) := do
  let __r1 ← block p sk 0
  let skSeed : Bytes := __r1
  let __r2 ← block p sk 1
  let skPrf : Bytes := __r2
  let __r3 ← block p sk 2
  let pkSeed : Bytes := __r3
  let __r4 ← block p sk 3
  let pkRoot : Bytes := __r4
  let __r5 ← hashPRFmsg prim p skPrf addrnd msg
  let r : Bytes := __r5
  let __r6 ← hashHmsg prim p r pkSeed pkRoot msg
  let digest : Bytes := __r6
  let __r7 ← tsBytesSlice digest 0 p.mdBytes
  let md : Bytes := __r7
  let __r8 ← digestTree p digest
  let idxTree : Nat := __r8
  let __r9 ← digestLeaf p digest
  let idxLeaf : Nat := __r9
  let __r10 ← withLayerTree 0 idxTree
  let __r11 ← setTypeAndClear __r10 FORS_TREE
  let __r12 ← withKeypair __r11 idxLeaf
  let adrs : Adrs := __r12
  let __r13 ← forsSign prim p md skSeed pkSeed adrs
  let sigFors : Bytes := __r13
  let __r14 ← forsPkFromSig prim p sigFors md pkSeed adrs
  let pkFors : Bytes := __r14
  let __r15 ← htSign prim p pkFors skSeed pkSeed idxTree idxLeaf
  let sigHt : Bytes := __r15
  let __r16 ← tsBytesConcat [r, sigFors, sigHt]
  pure __r16

def verifyInternalCore (prim : Primitives) (p : Parameters) (msg : Bytes) (sig : Bytes) (pk : Bytes) : TSM (Bool) := do
  let __len1 ← tsBytesLen sig
  if (__len1 != p.signatureBytes) then do
    pure false
  else do
    let __r2 ← block p pk 0
    let pkSeed : Bytes := __r2
    let __r3 ← block p pk 1
    let pkRoot : Bytes := __r3
    let __r4 ← tsBytesSlice sig 0 p.n
    let r : Bytes := __r4
    let __t5 ← tsAdd p.n p.forsSignatureBytes
    let __r6 ← tsBytesSlice sig p.n __t5
    let sigFors : Bytes := __r6
    let __t7 ← tsAdd p.n p.forsSignatureBytes
    let __len8 ← tsBytesLen sig
    let __r9 ← tsBytesSlice sig __t7 __len8
    let sigHt : Bytes := __r9
    let __r10 ← hashHmsg prim p r pkSeed pkRoot msg
    let digest : Bytes := __r10
    let __r11 ← tsBytesSlice digest 0 p.mdBytes
    let md : Bytes := __r11
    let __r12 ← digestTree p digest
    let idxTree : Nat := __r12
    let __r13 ← digestLeaf p digest
    let idxLeaf : Nat := __r13
    let __r14 ← withLayerTree 0 idxTree
    let __r15 ← setTypeAndClear __r14 FORS_TREE
    let __r16 ← withKeypair __r15 idxLeaf
    let adrs : Adrs := __r16
    let __r17 ← forsPkFromSig prim p sigFors md pkSeed adrs
    let pkFors : Bytes := __r17
    let __r18 ← htVerify prim p pkFors sigHt pkSeed idxTree idxLeaf pkRoot
    pure __r18

def withContext (msg : Bytes) (ctx : Bytes) : TSM (Bytes) := do
  let __r1 ← toByte 0 1
  let __len2 ← tsBytesLen ctx
  let __r3 ← toByte __len2 1
  let __r4 ← tsBytesConcat [__r1, __r3, ctx, msg]
  pure __r4

def signCore (prim : Primitives) (p : Parameters) (msg : Bytes) (ctx : Bytes) (sk : Bytes) (addrnd : Bytes) : TSM (Option Bytes) := do
  let __len1 ← tsBytesLen ctx
  if (__len1 > 255) then do
    pure none
  else do
    let __r2 ← withContext msg ctx
    let __r3 ← signInternalCore prim p __r2 sk addrnd
    pure (some __r3)

def verifyCore (prim : Primitives) (p : Parameters) (msg : Bytes) (sig : Bytes) (ctx : Bytes) (pk : Bytes) : TSM (Bool) := do
  let __len1 ← tsBytesLen ctx
  if (__len1 > 255) then do
    pure false
  else do
    let __r2 ← withContext msg ctx
    let __r3 ← verifyInternalCore prim p __r2 sig pk
    pure __r3

end Generated.Core
