import CoreTS.Semantics

/-! Auto-generated from src/primitives.ts by formal/extract/extract-core.mjs. Do not edit by hand. -/

set_option linter.unusedVariables false
namespace Generated.Primitives
open CoreTS

def K256 : List Nat := [1116352408, 1899447441, 3049323471, 3921009573, 961987163, 1508970993, 2453635748, 2870763221, 3624381080, 310598401, 607225278, 1426881987, 1925078388, 2162078206, 2614888103, 3248222580, 3835390401, 4022224774, 264347078, 604807628, 770255983, 1249150122, 1555081692, 1996064986, 2554220882, 2821834349, 2952996808, 3210313671, 3336571891, 3584528711, 113926993, 338241895, 666307205, 773529912, 1294757372, 1396182291, 1695183700, 1986661051, 2177026350, 2456956037, 2730485921, 2820302411, 3259730800, 3345764771, 3516065817, 3600352804, 4094571909, 275423344, 430227734, 506948616, 659060556, 883997877, 958139571, 1322822218, 1537002063, 1747873779, 1955562222, 2024104815, 2227730452, 2361852424, 2428436474, 2756734187, 3204031479, 3329325298]

def H256 : List Nat := [1779033703, 3144134277, 1013904242, 2773480762, 1359893119, 2600822924, 528734635, 1541459225]

def K512_HI : List Nat := [1116352408, 1899447441, 3049323471, 3921009573, 961987163, 1508970993, 2453635748, 2870763221, 3624381080, 310598401, 607225278, 1426881987, 1925078388, 2162078206, 2614888103, 3248222580, 3835390401, 4022224774, 264347078, 604807628, 770255983, 1249150122, 1555081692, 1996064986, 2554220882, 2821834349, 2952996808, 3210313671, 3336571891, 3584528711, 113926993, 338241895, 666307205, 773529912, 1294757372, 1396182291, 1695183700, 1986661051, 2177026350, 2456956037, 2730485921, 2820302411, 3259730800, 3345764771, 3516065817, 3600352804, 4094571909, 275423344, 430227734, 506948616, 659060556, 883997877, 958139571, 1322822218, 1537002063, 1747873779, 1955562222, 2024104815, 2227730452, 2361852424, 2428436474, 2756734187, 3204031479, 3329325298, 3391569614, 3515267271, 3940187606, 4118630271, 116418474, 174292421, 289380356, 460393269, 685471733, 852142971, 1017036298, 1126000580, 1288033470, 1501505948, 1607167915, 1816402316]

def K512_LO : List Nat := [3609767458, 602891725, 3964484399, 2173295548, 4081628472, 3053834265, 2937671579, 3664609560, 2734883394, 1164996542, 1323610764, 3590304994, 4068182383, 991336113, 633803317, 3479774868, 2666613458, 944711139, 2341262773, 2007800933, 1495990901, 1856431235, 3175218132, 2198950837, 3999719339, 766784016, 2566594879, 3203337956, 1034457026, 2466948901, 3758326383, 168717936, 1188179964, 1546045734, 1522805485, 2643833823, 2343527390, 1014477480, 1206759142, 344077627, 1290863460, 3158454273, 3505952657, 106217008, 3606008344, 1432725776, 1467031594, 851169720, 3100823752, 1363258195, 3750685593, 3785050280, 3318307427, 3812723403, 2003034995, 3602036899, 1575990012, 1125592928, 2716904306, 442776044, 593698344, 3733110249, 2999351573, 3815920427, 3928383900, 566280711, 3454069534, 4000239992, 1914138554, 2731055270, 3203993006, 320620315, 587496836, 1086792851, 365543100, 2618297676, 3409855158, 4234509866, 987167468, 1246189591]

def H512_HI : List Nat := [1779033703, 3144134277, 1013904242, 2773480762, 1359893119, 2600822924, 528734635, 1541459225]

def H512_LO : List Nat := [4089235720, 2227873595, 4271175723, 1595750129, 2917565137, 725511199, 4215389547, 327033209]

def KECCAK_ROT : List Nat := [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

def KECCAK_RC_HI : List Nat := [0, 0, 2147483648, 2147483648, 0, 0, 2147483648, 2147483648, 0, 0, 0, 0, 0, 2147483648, 2147483648, 2147483648, 2147483648, 2147483648, 0, 2147483648, 2147483648, 2147483648, 0, 2147483648]

def KECCAK_RC_LO : List Nat := [1, 32898, 32906, 2147516416, 32907, 2147483649, 2147516545, 32777, 138, 136, 2147516425, 2147483658, 2147516555, 139, 32905, 32771, 32770, 128, 32778, 2147483658, 2147516545, 32896, 2147483649, 2147516424]

def rotr32 (x : Nat) (r : Nat) : TSM (Nat) := do
  let __t1 ← tsUshr32 x r
  let __t2 ← tsSub 32 r
  let __t3 ← tsU32Shl x __t2
  let __t4 ← tsU32BitOr __t1 __t3
  let __u325 ← tsU32 __t4
  pure __u325

def primToByteBig (value : Nat) (len : Nat) : TSM (Bytes) := do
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

def sha256Pad (msg : Bytes) : TSM (Bytes) := do
  let __len1 ← tsBytesLen msg
  let __t2 ← tsMod __len1 64
  let __t3 ← tsSub 119 __t2
  let __t4 ← tsMod __t3 64
  let padZero : Nat := __t4
  let __len5 ← tsBytesLen msg
  let __r6 ← tsBigOfNum __len5
  let __t7 ← tsBigShl __r6 3
  let bitLen : Nat := __t7
  let __r8 ← tsBytesFromNums [128]
  let __r9 ← tsZeroBytes padZero
  let __r10 ← primToByteBig bitLen 8
  let __r11 ← tsBytesConcat [msg, __r8, __r9, __r10]
  pure __r11

def sha256Compress (st : List Nat) (block : Bytes) : TSM (List Nat) := do
  let w : List Nat := []
  let w ← tsMapRange 16 (fun i => do
    let __t1 ← tsMul 4 i
    let j : Nat := __t1
    let __el2 ← tsBytesGet block j
    let __t3 ← tsU32Shl __el2 24
    let __t4 ← tsAdd j 1
    let __el5 ← tsBytesGet block __t4
    let __t6 ← tsU32Shl __el5 16
    let __t7 ← tsU32BitOr __t3 __t6
    let __t8 ← tsAdd j 2
    let __el9 ← tsBytesGet block __t8
    let __t10 ← tsU32Shl __el9 8
    let __t11 ← tsU32BitOr __t7 __t10
    let __t12 ← tsAdd j 3
    let __el13 ← tsBytesGet block __t12
    let __t14 ← tsU32BitOr __t11 __el13
    let __u3215 ← tsU32 __t14
    pure __u3215)
  let w ← tsForRange 48 w (fun w t => do
    let __t16 ← tsAdd t 16
    let idx : Nat := __t16
    let __t17 ← tsSub idx 15
    let __el18 ← tsArrGet w __t17
    let x : Nat := __el18
    let __t19 ← tsSub idx 2
    let __el20 ← tsArrGet w __t19
    let y : Nat := __el20
    let __r21 ← rotr32 x 7
    let __r22 ← rotr32 x 18
    let __t23 ← tsBitXor32 __r21 __r22
    let __t24 ← tsUshr32 x 3
    let __t25 ← tsBitXor32 __t23 __t24
    let __u3226 ← tsU32 __t25
    let s0 : Nat := __u3226
    let __r27 ← rotr32 y 17
    let __r28 ← rotr32 y 19
    let __t29 ← tsBitXor32 __r27 __r28
    let __t30 ← tsUshr32 y 10
    let __t31 ← tsBitXor32 __t29 __t30
    let __u3232 ← tsU32 __t31
    let s1 : Nat := __u3232
    let __t33 ← tsSub idx 7
    let __el34 ← tsArrGet w __t33
    let __t35 ← tsAdd s1 __el34
    let __t36 ← tsAdd __t35 s0
    let __t37 ← tsSub idx 16
    let __el38 ← tsArrGet w __t37
    let __t39 ← tsAdd __t36 __el38
    let __u3240 ← tsU32 __t39
    let w := w ++ [__u3240]
    pure w)
  let __el41 ← tsArrGet st 0
  let a : Nat := __el41
  let __el42 ← tsArrGet st 1
  let b : Nat := __el42
  let __el43 ← tsArrGet st 2
  let c : Nat := __el43
  let __el44 ← tsArrGet st 3
  let d : Nat := __el44
  let __el45 ← tsArrGet st 4
  let e : Nat := __el45
  let __el46 ← tsArrGet st 5
  let f : Nat := __el46
  let __el47 ← tsArrGet st 6
  let g : Nat := __el47
  let __el48 ← tsArrGet st 7
  let h : Nat := __el48
  let (h, g, f, e, d, c, b, a) ← tsForRange 64 (h, g, f, e, d, c, b, a) (fun (h, g, f, e, d, c, b, a) t => do
    let __r49 ← rotr32 e 6
    let __r50 ← rotr32 e 11
    let __t51 ← tsBitXor32 __r49 __r50
    let __r52 ← rotr32 e 25
    let __t53 ← tsBitXor32 __t51 __r52
    let __u3254 ← tsU32 __t53
    let S1 : Nat := __u3254
    let __t55 ← tsBitAnd32 e f
    let __not56 ← tsU32BitNot e
    let __u3257 ← tsU32 __not56
    let __t58 ← tsBitAnd32 __u3257 g
    let __t59 ← tsBitXor32 __t55 __t58
    let __u3260 ← tsU32 __t59
    let ch : Nat := __u3260
    let __t61 ← tsAdd h S1
    let __t62 ← tsAdd __t61 ch
    let __el63 ← tsArrGet K256 t
    let __t64 ← tsAdd __t62 __el63
    let __el65 ← tsArrGet w t
    let __t66 ← tsAdd __t64 __el65
    let __u3267 ← tsU32 __t66
    let t1 : Nat := __u3267
    let __r68 ← rotr32 a 2
    let __r69 ← rotr32 a 13
    let __t70 ← tsBitXor32 __r68 __r69
    let __r71 ← rotr32 a 22
    let __t72 ← tsBitXor32 __t70 __r71
    let __u3273 ← tsU32 __t72
    let S0 : Nat := __u3273
    let __t74 ← tsBitAnd32 a b
    let __t75 ← tsBitAnd32 a c
    let __t76 ← tsBitXor32 __t74 __t75
    let __t77 ← tsBitAnd32 b c
    let __t78 ← tsBitXor32 __t76 __t77
    let __u3279 ← tsU32 __t78
    let maj : Nat := __u3279
    let __t80 ← tsAdd S0 maj
    let __u3281 ← tsU32 __t80
    let t2 : Nat := __u3281
    let h := g
    let g := f
    let f := e
    let __t82 ← tsAdd d t1
    let __u3283 ← tsU32 __t82
    let e := __u3283
    let d := c
    let c := b
    let b := a
    let __t84 ← tsAdd t1 t2
    let __u3285 ← tsU32 __t84
    let a := __u3285
    pure (h, g, f, e, d, c, b, a))
  let __el86 ← tsArrGet st 0
  let __t87 ← tsAdd __el86 a
  let __u3288 ← tsU32 __t87
  let __el89 ← tsArrGet st 1
  let __t90 ← tsAdd __el89 b
  let __u3291 ← tsU32 __t90
  let __el92 ← tsArrGet st 2
  let __t93 ← tsAdd __el92 c
  let __u3294 ← tsU32 __t93
  let __el95 ← tsArrGet st 3
  let __t96 ← tsAdd __el95 d
  let __u3297 ← tsU32 __t96
  let __el98 ← tsArrGet st 4
  let __t99 ← tsAdd __el98 e
  let __u32100 ← tsU32 __t99
  let __el101 ← tsArrGet st 5
  let __t102 ← tsAdd __el101 f
  let __u32103 ← tsU32 __t102
  let __el104 ← tsArrGet st 6
  let __t105 ← tsAdd __el104 g
  let __u32106 ← tsU32 __t105
  let __el107 ← tsArrGet st 7
  let __t108 ← tsAdd __el107 h
  let __u32109 ← tsU32 __t108
  pure [__u3288, __u3291, __u3294, __u3297, __u32100, __u32103, __u32106, __u32109]

def sha256Core (msg : Bytes) : TSM (Bytes) := do
  let __r1 ← sha256Pad msg
  let p : Bytes := __r1
  let st : List Nat := H256
  let __len2 ← tsBytesLen p
  let __div3 ← tsDivFloor __len2 64
  let blocks : Nat := __div3
  let st ← tsForRange blocks st (fun st k => do
    let __t4 ← tsMul 64 k
    let __t5 ← tsMul 64 k
    let __t6 ← tsAdd __t5 64
    let __r7 ← tsBytesSlice p __t4 __t6
    let __r8 ← sha256Compress st __r7
    let st := __r8
    pure st)
  let chunks : List Bytes := []
  let chunks ← tsMapRange 8 (fun i => do
    let __el9 ← tsArrGet st i
    let v : Nat := __el9
    let __t10 ← tsUshr32 v 24
    let __t11 ← tsBitAnd32 __t10 255
    let __t12 ← tsUshr32 v 16
    let __t13 ← tsBitAnd32 __t12 255
    let __t14 ← tsUshr32 v 8
    let __t15 ← tsBitAnd32 __t14 255
    let __t16 ← tsBitAnd32 v 255
    let __r17 ← tsBytesFromNums [__t11, __t13, __t15, __t16]
    pure __r17)
  let __r18 ← tsBytesConcat chunks
  pure __r18

def sha512Pad (msg : Bytes) : TSM (Bytes) := do
  let __len1 ← tsBytesLen msg
  let __t2 ← tsMod __len1 128
  let __t3 ← tsSub 239 __t2
  let __t4 ← tsMod __t3 128
  let padZero : Nat := __t4
  let __len5 ← tsBytesLen msg
  let __r6 ← tsBigOfNum __len5
  let __t7 ← tsBigShl __r6 3
  let bitLen : Nat := __t7
  let __r8 ← tsBytesFromNums [128]
  let __r9 ← tsZeroBytes padZero
  let __r10 ← primToByteBig bitLen 16
  let __r11 ← tsBytesConcat [msg, __r8, __r9, __r10]
  pure __r11

def sha512Compress (stHi : List Nat) (stLo : List Nat) (block : Bytes) : TSM (U64State) := do
  let wHi : List Nat := []
  let wLo : List Nat := []
  let (wHi, wLo) ← tsForRange 16 (wHi, wLo) (fun (wHi, wLo) i => do
    let __t1 ← tsMul 8 i
    let j : Nat := __t1
    let __el2 ← tsBytesGet block j
    let __t3 ← tsU32Shl __el2 24
    let __t4 ← tsAdd j 1
    let __el5 ← tsBytesGet block __t4
    let __t6 ← tsU32Shl __el5 16
    let __t7 ← tsU32BitOr __t3 __t6
    let __t8 ← tsAdd j 2
    let __el9 ← tsBytesGet block __t8
    let __t10 ← tsU32Shl __el9 8
    let __t11 ← tsU32BitOr __t7 __t10
    let __t12 ← tsAdd j 3
    let __el13 ← tsBytesGet block __t12
    let __t14 ← tsU32BitOr __t11 __el13
    let __u3215 ← tsU32 __t14
    let wHi := wHi ++ [__u3215]
    let __t16 ← tsAdd j 4
    let __el17 ← tsBytesGet block __t16
    let __t18 ← tsU32Shl __el17 24
    let __t19 ← tsAdd j 5
    let __el20 ← tsBytesGet block __t19
    let __t21 ← tsU32Shl __el20 16
    let __t22 ← tsU32BitOr __t18 __t21
    let __t23 ← tsAdd j 6
    let __el24 ← tsBytesGet block __t23
    let __t25 ← tsU32Shl __el24 8
    let __t26 ← tsU32BitOr __t22 __t25
    let __t27 ← tsAdd j 7
    let __el28 ← tsBytesGet block __t27
    let __t29 ← tsU32BitOr __t26 __el28
    let __u3230 ← tsU32 __t29
    let wLo := wLo ++ [__u3230]
    pure (wHi, wLo))
  let (wLo, wHi) ← tsForRange 64 (wLo, wHi) (fun (wLo, wHi) t => do
    let __t31 ← tsAdd t 16
    let idx : Nat := __t31
    let __t32 ← tsSub idx 15
    let __el33 ← tsArrGet wHi __t32
    let xh : Nat := __el33
    let __t34 ← tsSub idx 15
    let __el35 ← tsArrGet wLo __t34
    let xl : Nat := __el35
    let __t36 ← tsUshr32 xh 1
    let __t37 ← tsU32Shl xl 31
    let __t38 ← tsU32BitOr __t36 __t37
    let __t39 ← tsUshr32 xh 8
    let __t40 ← tsU32Shl xl 24
    let __t41 ← tsU32BitOr __t39 __t40
    let __t42 ← tsBitXor32 __t38 __t41
    let __t43 ← tsUshr32 xh 7
    let __t44 ← tsBitXor32 __t42 __t43
    let __u3245 ← tsU32 __t44
    let s0h : Nat := __u3245
    let __t46 ← tsUshr32 xl 1
    let __t47 ← tsU32Shl xh 31
    let __t48 ← tsU32BitOr __t46 __t47
    let __t49 ← tsUshr32 xl 8
    let __t50 ← tsU32Shl xh 24
    let __t51 ← tsU32BitOr __t49 __t50
    let __t52 ← tsBitXor32 __t48 __t51
    let __t53 ← tsUshr32 xl 7
    let __t54 ← tsU32Shl xh 25
    let __t55 ← tsU32BitOr __t53 __t54
    let __t56 ← tsBitXor32 __t52 __t55
    let __u3257 ← tsU32 __t56
    let s0l : Nat := __u3257
    let __t58 ← tsSub idx 2
    let __el59 ← tsArrGet wHi __t58
    let yh : Nat := __el59
    let __t60 ← tsSub idx 2
    let __el61 ← tsArrGet wLo __t60
    let yl : Nat := __el61
    let __t62 ← tsUshr32 yh 19
    let __t63 ← tsU32Shl yl 13
    let __t64 ← tsU32BitOr __t62 __t63
    let __t65 ← tsUshr32 yl 29
    let __t66 ← tsU32Shl yh 3
    let __t67 ← tsU32BitOr __t65 __t66
    let __t68 ← tsBitXor32 __t64 __t67
    let __t69 ← tsUshr32 yh 6
    let __t70 ← tsBitXor32 __t68 __t69
    let __u3271 ← tsU32 __t70
    let s1h : Nat := __u3271
    let __t72 ← tsUshr32 yl 19
    let __t73 ← tsU32Shl yh 13
    let __t74 ← tsU32BitOr __t72 __t73
    let __t75 ← tsUshr32 yh 29
    let __t76 ← tsU32Shl yl 3
    let __t77 ← tsU32BitOr __t75 __t76
    let __t78 ← tsBitXor32 __t74 __t77
    let __t79 ← tsUshr32 yl 6
    let __t80 ← tsU32Shl yh 26
    let __t81 ← tsU32BitOr __t79 __t80
    let __t82 ← tsBitXor32 __t78 __t81
    let __u3283 ← tsU32 __t82
    let s1l : Nat := __u3283
    let __t84 ← tsSub idx 7
    let __el85 ← tsArrGet wLo __t84
    let __t86 ← tsAdd s1l __el85
    let __t87 ← tsAdd __t86 s0l
    let __t88 ← tsSub idx 16
    let __el89 ← tsArrGet wLo __t88
    let __t90 ← tsAdd __t87 __el89
    let loSum : Nat := __t90
    let __div91 ← tsDivFloor loSum 4294967296
    let carry : Nat := __div91
    let __u3292 ← tsU32 loSum
    let wLo := wLo ++ [__u3292]
    let __t93 ← tsSub idx 7
    let __el94 ← tsArrGet wHi __t93
    let __t95 ← tsAdd s1h __el94
    let __t96 ← tsAdd __t95 s0h
    let __t97 ← tsSub idx 16
    let __el98 ← tsArrGet wHi __t97
    let __t99 ← tsAdd __t96 __el98
    let __t100 ← tsAdd __t99 carry
    let __u32101 ← tsU32 __t100
    let wHi := wHi ++ [__u32101]
    pure (wLo, wHi))
  let __el102 ← tsArrGet stHi 0
  let ah : Nat := __el102
  let __el103 ← tsArrGet stLo 0
  let al : Nat := __el103
  let __el104 ← tsArrGet stHi 1
  let bh : Nat := __el104
  let __el105 ← tsArrGet stLo 1
  let bl : Nat := __el105
  let __el106 ← tsArrGet stHi 2
  let ch : Nat := __el106
  let __el107 ← tsArrGet stLo 2
  let cl : Nat := __el107
  let __el108 ← tsArrGet stHi 3
  let dh : Nat := __el108
  let __el109 ← tsArrGet stLo 3
  let dl : Nat := __el109
  let __el110 ← tsArrGet stHi 4
  let eh : Nat := __el110
  let __el111 ← tsArrGet stLo 4
  let el : Nat := __el111
  let __el112 ← tsArrGet stHi 5
  let fh : Nat := __el112
  let __el113 ← tsArrGet stLo 5
  let fl : Nat := __el113
  let __el114 ← tsArrGet stHi 6
  let gh : Nat := __el114
  let __el115 ← tsArrGet stLo 6
  let gl : Nat := __el115
  let __el116 ← tsArrGet stHi 7
  let hh : Nat := __el116
  let __el117 ← tsArrGet stLo 7
  let hl : Nat := __el117
  let (hh, hl, gh, gl, fh, fl, el, eh, dh, dl, ch, cl, bh, bl, al, ah) ← tsForRange 80 (hh, hl, gh, gl, fh, fl, el, eh, dh, dl, ch, cl, bh, bl, al, ah) (fun (hh, hl, gh, gl, fh, fl, el, eh, dh, dl, ch, cl, bh, bl, al, ah) t => do
    let __t118 ← tsUshr32 eh 14
    let __t119 ← tsU32Shl el 18
    let __t120 ← tsU32BitOr __t118 __t119
    let __t121 ← tsUshr32 eh 18
    let __t122 ← tsU32Shl el 14
    let __t123 ← tsU32BitOr __t121 __t122
    let __t124 ← tsBitXor32 __t120 __t123
    let __t125 ← tsUshr32 el 9
    let __t126 ← tsU32Shl eh 23
    let __t127 ← tsU32BitOr __t125 __t126
    let __t128 ← tsBitXor32 __t124 __t127
    let __u32129 ← tsU32 __t128
    let S1h : Nat := __u32129
    let __t130 ← tsUshr32 el 14
    let __t131 ← tsU32Shl eh 18
    let __t132 ← tsU32BitOr __t130 __t131
    let __t133 ← tsUshr32 el 18
    let __t134 ← tsU32Shl eh 14
    let __t135 ← tsU32BitOr __t133 __t134
    let __t136 ← tsBitXor32 __t132 __t135
    let __t137 ← tsUshr32 eh 9
    let __t138 ← tsU32Shl el 23
    let __t139 ← tsU32BitOr __t137 __t138
    let __t140 ← tsBitXor32 __t136 __t139
    let __u32141 ← tsU32 __t140
    let S1l : Nat := __u32141
    let __t142 ← tsBitAnd32 eh fh
    let __not143 ← tsU32BitNot eh
    let __u32144 ← tsU32 __not143
    let __t145 ← tsBitAnd32 __u32144 gh
    let __t146 ← tsBitXor32 __t142 __t145
    let __u32147 ← tsU32 __t146
    let chh : Nat := __u32147
    let __t148 ← tsBitAnd32 el fl
    let __not149 ← tsU32BitNot el
    let __u32150 ← tsU32 __not149
    let __t151 ← tsBitAnd32 __u32150 gl
    let __t152 ← tsBitXor32 __t148 __t151
    let __u32153 ← tsU32 __t152
    let chl : Nat := __u32153
    let __t154 ← tsAdd hl S1l
    let __t155 ← tsAdd __t154 chl
    let __el156 ← tsArrGet K512_LO t
    let __t157 ← tsAdd __t155 __el156
    let __el158 ← tsArrGet wLo t
    let __t159 ← tsAdd __t157 __el158
    let t1lSum : Nat := __t159
    let __u32160 ← tsU32 t1lSum
    let t1l : Nat := __u32160
    let __t161 ← tsAdd hh S1h
    let __t162 ← tsAdd __t161 chh
    let __el163 ← tsArrGet K512_HI t
    let __t164 ← tsAdd __t162 __el163
    let __el165 ← tsArrGet wHi t
    let __t166 ← tsAdd __t164 __el165
    let __div167 ← tsDivFloor t1lSum 4294967296
    let __t168 ← tsAdd __t166 __div167
    let __u32169 ← tsU32 __t168
    let t1h : Nat := __u32169
    let __t170 ← tsUshr32 ah 28
    let __t171 ← tsU32Shl al 4
    let __t172 ← tsU32BitOr __t170 __t171
    let __t173 ← tsUshr32 al 2
    let __t174 ← tsU32Shl ah 30
    let __t175 ← tsU32BitOr __t173 __t174
    let __t176 ← tsBitXor32 __t172 __t175
    let __t177 ← tsUshr32 al 7
    let __t178 ← tsU32Shl ah 25
    let __t179 ← tsU32BitOr __t177 __t178
    let __t180 ← tsBitXor32 __t176 __t179
    let __u32181 ← tsU32 __t180
    let S0h : Nat := __u32181
    let __t182 ← tsUshr32 al 28
    let __t183 ← tsU32Shl ah 4
    let __t184 ← tsU32BitOr __t182 __t183
    let __t185 ← tsUshr32 ah 2
    let __t186 ← tsU32Shl al 30
    let __t187 ← tsU32BitOr __t185 __t186
    let __t188 ← tsBitXor32 __t184 __t187
    let __t189 ← tsUshr32 ah 7
    let __t190 ← tsU32Shl al 25
    let __t191 ← tsU32BitOr __t189 __t190
    let __t192 ← tsBitXor32 __t188 __t191
    let __u32193 ← tsU32 __t192
    let S0l : Nat := __u32193
    let __t194 ← tsBitAnd32 ah bh
    let __t195 ← tsBitAnd32 ah ch
    let __t196 ← tsBitXor32 __t194 __t195
    let __t197 ← tsBitAnd32 bh ch
    let __t198 ← tsBitXor32 __t196 __t197
    let __u32199 ← tsU32 __t198
    let majh : Nat := __u32199
    let __t200 ← tsBitAnd32 al bl
    let __t201 ← tsBitAnd32 al cl
    let __t202 ← tsBitXor32 __t200 __t201
    let __t203 ← tsBitAnd32 bl cl
    let __t204 ← tsBitXor32 __t202 __t203
    let __u32205 ← tsU32 __t204
    let majl : Nat := __u32205
    let __t206 ← tsAdd S0l majl
    let t2lSum : Nat := __t206
    let __u32207 ← tsU32 t2lSum
    let t2l : Nat := __u32207
    let __t208 ← tsAdd S0h majh
    let __div209 ← tsDivFloor t2lSum 4294967296
    let __t210 ← tsAdd __t208 __div209
    let __u32211 ← tsU32 __t210
    let t2h : Nat := __u32211
    let __t212 ← tsAdd dl t1l
    let newElSum : Nat := __t212
    let __t213 ← tsAdd t1l t2l
    let newAlSum : Nat := __t213
    let hh := gh
    let hl := gl
    let gh := fh
    let gl := fl
    let fh := eh
    let fl := el
    let __u32214 ← tsU32 newElSum
    let el := __u32214
    let __t215 ← tsAdd dh t1h
    let __div216 ← tsDivFloor newElSum 4294967296
    let __t217 ← tsAdd __t215 __div216
    let __u32218 ← tsU32 __t217
    let eh := __u32218
    let dh := ch
    let dl := cl
    let ch := bh
    let cl := bl
    let bh := ah
    let bl := al
    let __u32219 ← tsU32 newAlSum
    let al := __u32219
    let __t220 ← tsAdd t1h t2h
    let __div221 ← tsDivFloor newAlSum 4294967296
    let __t222 ← tsAdd __t220 __div221
    let __u32223 ← tsU32 __t222
    let ah := __u32223
    pure (hh, hl, gh, gl, fh, fl, el, eh, dh, dl, ch, cl, bh, bl, al, ah))
  let addH : List Nat := [ah, bh, ch, dh, eh, fh, gh, hh]
  let addL : List Nat := [al, bl, cl, dl, el, fl, gl, hl]
  let outHi : List Nat := []
  let outLo : List Nat := []
  let (outLo, outHi) ← tsForRange 8 (outLo, outHi) (fun (outLo, outHi) i => do
    let __el224 ← tsArrGet stLo i
    let __el225 ← tsArrGet addL i
    let __t226 ← tsAdd __el224 __el225
    let s : Nat := __t226
    let __u32227 ← tsU32 s
    let outLo := outLo ++ [__u32227]
    let __el228 ← tsArrGet stHi i
    let __el229 ← tsArrGet addH i
    let __t230 ← tsAdd __el228 __el229
    let __div231 ← tsDivFloor s 4294967296
    let __t232 ← tsAdd __t230 __div231
    let __u32233 ← tsU32 __t232
    let outHi := outHi ++ [__u32233]
    pure (outLo, outHi))
  pure ({ hi := outHi, lo := outLo } : U64State)

def sha512Core (msg : Bytes) : TSM (Bytes) := do
  let __r1 ← sha512Pad msg
  let p : Bytes := __r1
  let stHi : List Nat := H512_HI
  let stLo : List Nat := H512_LO
  let __len2 ← tsBytesLen p
  let __div3 ← tsDivFloor __len2 128
  let blocks : Nat := __div3
  let (stHi, stLo) ← tsForRange blocks (stHi, stLo) (fun (stHi, stLo) k => do
    let __t4 ← tsMul 128 k
    let __t5 ← tsMul 128 k
    let __t6 ← tsAdd __t5 128
    let __r7 ← tsBytesSlice p __t4 __t6
    let __r8 ← sha512Compress stHi stLo __r7
    let nxt : U64State := __r8
    let stHi := nxt.hi
    let stLo := nxt.lo
    pure (stHi, stLo))
  let chunks : List Bytes := []
  let chunks ← tsMapRange 8 (fun i => do
    let __el9 ← tsArrGet stHi i
    let h : Nat := __el9
    let __el10 ← tsArrGet stLo i
    let l : Nat := __el10
    let __t11 ← tsUshr32 h 24
    let __t12 ← tsBitAnd32 __t11 255
    let __t13 ← tsUshr32 h 16
    let __t14 ← tsBitAnd32 __t13 255
    let __t15 ← tsUshr32 h 8
    let __t16 ← tsBitAnd32 __t15 255
    let __t17 ← tsBitAnd32 h 255
    let __t18 ← tsUshr32 l 24
    let __t19 ← tsBitAnd32 __t18 255
    let __t20 ← tsUshr32 l 16
    let __t21 ← tsBitAnd32 __t20 255
    let __t22 ← tsUshr32 l 8
    let __t23 ← tsBitAnd32 __t22 255
    let __t24 ← tsBitAnd32 l 255
    let __r25 ← tsBytesFromNums [__t12, __t14, __t16, __t17, __t19, __t21, __t23, __t24]
    pure __r25)
  let __r26 ← tsBytesConcat chunks
  pure __r26

def keccakRound (hi : List Nat) (lo : List Nat) (r : Nat) : TSM (U64State) := do
  let cHi : List Nat := []
  let cLo : List Nat := []
  let (cHi, cLo) ← tsForRange 5 (cHi, cLo) (fun (cHi, cLo) x => do
    let __el1 ← tsArrGet hi x
    let __t2 ← tsAdd x 5
    let __el3 ← tsArrGet hi __t2
    let __t4 ← tsBitXor32 __el1 __el3
    let __t5 ← tsAdd x 10
    let __el6 ← tsArrGet hi __t5
    let __t7 ← tsBitXor32 __t4 __el6
    let __t8 ← tsAdd x 15
    let __el9 ← tsArrGet hi __t8
    let __t10 ← tsBitXor32 __t7 __el9
    let __t11 ← tsAdd x 20
    let __el12 ← tsArrGet hi __t11
    let __t13 ← tsBitXor32 __t10 __el12
    let __u3214 ← tsU32 __t13
    let cHi := cHi ++ [__u3214]
    let __el15 ← tsArrGet lo x
    let __t16 ← tsAdd x 5
    let __el17 ← tsArrGet lo __t16
    let __t18 ← tsBitXor32 __el15 __el17
    let __t19 ← tsAdd x 10
    let __el20 ← tsArrGet lo __t19
    let __t21 ← tsBitXor32 __t18 __el20
    let __t22 ← tsAdd x 15
    let __el23 ← tsArrGet lo __t22
    let __t24 ← tsBitXor32 __t21 __el23
    let __t25 ← tsAdd x 20
    let __el26 ← tsArrGet lo __t25
    let __t27 ← tsBitXor32 __t24 __el26
    let __u3228 ← tsU32 __t27
    let cLo := cLo ++ [__u3228]
    pure (cHi, cLo))
  let dHi : List Nat := []
  let dLo : List Nat := []
  let (dHi, dLo) ← tsForRange 5 (dHi, dLo) (fun (dHi, dLo) x => do
    let __t29 ← tsAdd x 4
    let __t30 ← tsMod __t29 5
    let x4 : Nat := __t30
    let __t31 ← tsAdd x 1
    let __t32 ← tsMod __t31 5
    let x1 : Nat := __t32
    let __el33 ← tsArrGet cHi x4
    let __el34 ← tsArrGet cHi x1
    let __t35 ← tsU32Shl __el34 1
    let __el36 ← tsArrGet cLo x1
    let __t37 ← tsUshr32 __el36 31
    let __t38 ← tsU32BitOr __t35 __t37
    let __t39 ← tsBitXor32 __el33 __t38
    let __u3240 ← tsU32 __t39
    let dHi := dHi ++ [__u3240]
    let __el41 ← tsArrGet cLo x4
    let __el42 ← tsArrGet cLo x1
    let __t43 ← tsU32Shl __el42 1
    let __el44 ← tsArrGet cHi x1
    let __t45 ← tsUshr32 __el44 31
    let __t46 ← tsU32BitOr __t43 __t45
    let __t47 ← tsBitXor32 __el41 __t46
    let __u3248 ← tsU32 __t47
    let dLo := dLo ++ [__u3248]
    pure (dHi, dLo))
  let bHi : List Nat := []
  let bLo : List Nat := []
  let (bHi, bLo) ← tsForRange 25 (bHi, bLo) (fun (bHi, bLo) i => do
    let __t49 ← tsMod i 5
    let x : Nat := __t49
    let __div50 ← tsDivFloor i 5
    let y : Nat := __div50
    let __t51 ← tsMul 3 y
    let __t52 ← tsAdd x __t51
    let __t53 ← tsMod __t52 5
    let __t54 ← tsMul 5 x
    let __t55 ← tsAdd __t53 __t54
    let src : Nat := __t55
    let __el56 ← tsArrGet hi src
    let __t57 ← tsMod src 5
    let __el58 ← tsArrGet dHi __t57
    let __t59 ← tsBitXor32 __el56 __el58
    let __u3260 ← tsU32 __t59
    let th : Nat := __u3260
    let __el61 ← tsArrGet lo src
    let __t62 ← tsMod src 5
    let __el63 ← tsArrGet dLo __t62
    let __t64 ← tsBitXor32 __el61 __el63
    let __u3265 ← tsU32 __t64
    let tl : Nat := __u3265
    let __el66 ← tsArrGet KECCAK_ROT src
    let rot : Nat := __el66
    let (bHi, bLo) ← if (rot == 0) then do
      let bHi := bHi ++ [th]
      let bLo := bLo ++ [tl]
      pure (bHi, bLo)
    else do
      let (bHi, bLo) ← if (rot < 32) then do
        let __t67 ← tsU32Shl th rot
        let __t68 ← tsSub 32 rot
        let __t69 ← tsUshr32 tl __t68
        let __t70 ← tsU32BitOr __t67 __t69
        let __u3271 ← tsU32 __t70
        let bHi := bHi ++ [__u3271]
        let __t72 ← tsU32Shl tl rot
        let __t73 ← tsSub 32 rot
        let __t74 ← tsUshr32 th __t73
        let __t75 ← tsU32BitOr __t72 __t74
        let __u3276 ← tsU32 __t75
        let bLo := bLo ++ [__u3276]
        pure (bHi, bLo)
      else do
        let __t77 ← tsSub rot 32
        let s : Nat := __t77
        let __t78 ← tsU32Shl tl s
        let __t79 ← tsSub 32 s
        let __t80 ← tsUshr32 th __t79
        let __t81 ← tsU32BitOr __t78 __t80
        let __u3282 ← tsU32 __t81
        let bHi := bHi ++ [__u3282]
        let __t83 ← tsU32Shl th s
        let __t84 ← tsSub 32 s
        let __t85 ← tsUshr32 tl __t84
        let __t86 ← tsU32BitOr __t83 __t85
        let __u3287 ← tsU32 __t86
        let bLo := bLo ++ [__u3287]
        pure (bHi, bLo)
      pure (bHi, bLo)
    pure (bHi, bLo))
  let nHi : List Nat := []
  let nLo : List Nat := []
  let (nHi, nLo) ← tsForRange 25 (nHi, nLo) (fun (nHi, nLo) i => do
    let __div88 ← tsDivFloor i 5
    let __t89 ← tsMul __div88 5
    let row : Nat := __t89
    let __t90 ← tsAdd i 1
    let __t91 ← tsMod __t90 5
    let __t92 ← tsAdd row __t91
    let i1 : Nat := __t92
    let __t93 ← tsAdd i 2
    let __t94 ← tsMod __t93 5
    let __t95 ← tsAdd row __t94
    let i2 : Nat := __t95
    let __el96 ← tsArrGet bHi i
    let __el97 ← tsArrGet bHi i1
    let __not98 ← tsU32BitNot __el97
    let __u3299 ← tsU32 __not98
    let __el100 ← tsArrGet bHi i2
    let __t101 ← tsBitAnd32 __u3299 __el100
    let __t102 ← tsBitXor32 __el96 __t101
    let __u32103 ← tsU32 __t102
    let vh : Nat := __u32103
    let __el104 ← tsArrGet bLo i
    let __el105 ← tsArrGet bLo i1
    let __not106 ← tsU32BitNot __el105
    let __u32107 ← tsU32 __not106
    let __el108 ← tsArrGet bLo i2
    let __t109 ← tsBitAnd32 __u32107 __el108
    let __t110 ← tsBitXor32 __el104 __t109
    let __u32111 ← tsU32 __t110
    let vl : Nat := __u32111
    let (nHi, nLo) ← if (i == 0) then do
      let __el112 ← tsArrGet KECCAK_RC_HI r
      let __t113 ← tsBitXor32 vh __el112
      let __u32114 ← tsU32 __t113
      let nHi := nHi ++ [__u32114]
      let __el115 ← tsArrGet KECCAK_RC_LO r
      let __t116 ← tsBitXor32 vl __el115
      let __u32117 ← tsU32 __t116
      let nLo := nLo ++ [__u32117]
      pure (nHi, nLo)
    else do
      let nHi := nHi ++ [vh]
      let nLo := nLo ++ [vl]
      pure (nHi, nLo)
    pure (nHi, nLo))
  pure ({ hi := nHi, lo := nLo } : U64State)

def keccakPermute (aHi : List Nat) (aLo : List Nat) : TSM (U64State) := do
  let hi : List Nat := aHi
  let lo : List Nat := aLo
  let (hi, lo) ← tsForRange 24 (hi, lo) (fun (hi, lo) r => do
    let __r1 ← keccakRound hi lo r
    let nxt : U64State := __r1
    let hi := nxt.hi
    let lo := nxt.lo
    pure (hi, lo))
  pure ({ hi := hi, lo := lo } : U64State)

def keccakAbsorbBlock (hi : List Nat) (lo : List Nat) (block : Bytes) : TSM (U64State) := do
  let xHi : List Nat := []
  let xLo : List Nat := []
  let (xHi, xLo) ← tsForRange 25 (xHi, xLo) (fun (xHi, xLo) lane => do
    let (xHi, xLo) ← if (lane < 17) then do
      let __t1 ← tsMul lane 8
      let j : Nat := __t1
      let __el2 ← tsBytesGet block j
      let __t3 ← tsAdd j 1
      let __el4 ← tsBytesGet block __t3
      let __t5 ← tsU32Shl __el4 8
      let __t6 ← tsU32BitOr __el2 __t5
      let __t7 ← tsAdd j 2
      let __el8 ← tsBytesGet block __t7
      let __t9 ← tsU32Shl __el8 16
      let __t10 ← tsU32BitOr __t6 __t9
      let __t11 ← tsAdd j 3
      let __el12 ← tsBytesGet block __t11
      let __t13 ← tsU32Shl __el12 24
      let __t14 ← tsU32BitOr __t10 __t13
      let __u3215 ← tsU32 __t14
      let wl : Nat := __u3215
      let __t16 ← tsAdd j 4
      let __el17 ← tsBytesGet block __t16
      let __t18 ← tsAdd j 5
      let __el19 ← tsBytesGet block __t18
      let __t20 ← tsU32Shl __el19 8
      let __t21 ← tsU32BitOr __el17 __t20
      let __t22 ← tsAdd j 6
      let __el23 ← tsBytesGet block __t22
      let __t24 ← tsU32Shl __el23 16
      let __t25 ← tsU32BitOr __t21 __t24
      let __t26 ← tsAdd j 7
      let __el27 ← tsBytesGet block __t26
      let __t28 ← tsU32Shl __el27 24
      let __t29 ← tsU32BitOr __t25 __t28
      let __u3230 ← tsU32 __t29
      let wh : Nat := __u3230
      let __el31 ← tsArrGet hi lane
      let __t32 ← tsBitXor32 __el31 wh
      let __u3233 ← tsU32 __t32
      let xHi := xHi ++ [__u3233]
      let __el34 ← tsArrGet lo lane
      let __t35 ← tsBitXor32 __el34 wl
      let __u3236 ← tsU32 __t35
      let xLo := xLo ++ [__u3236]
      pure (xHi, xLo)
    else do
      let __el37 ← tsArrGet hi lane
      let xHi := xHi ++ [__el37]
      let __el38 ← tsArrGet lo lane
      let xLo := xLo ++ [__el38]
      pure (xHi, xLo)
    pure (xHi, xLo))
  let __r39 ← keccakPermute xHi xLo
  pure __r39

def shake256Core (msg : Bytes) (outLen : Nat) : TSM (Bytes) := do
  let initHi : List Nat := []
  let initLo : List Nat := []
  let (initHi, initLo) ← tsForRange 25 (initHi, initLo) (fun (initHi, initLo) i => do
    let initHi := initHi ++ [0]
    let initLo := initLo ++ [0]
    pure (initHi, initLo))
  let hi : List Nat := initHi
  let lo : List Nat := initLo
  let __len1 ← tsBytesLen msg
  let __div2 ← tsDivFloor __len1 136
  let fullBlocks : Nat := __div2
  let (hi, lo) ← tsForRange fullBlocks (hi, lo) (fun (hi, lo) b => do
    let __t3 ← tsMul b 136
    let __t4 ← tsMul b 136
    let __t5 ← tsAdd __t4 136
    let __r6 ← tsBytesSlice msg __t3 __t5
    let __r7 ← keccakAbsorbBlock hi lo __r6
    let nxt : U64State := __r7
    let hi := nxt.hi
    let lo := nxt.lo
    pure (hi, lo))
  let __len8 ← tsBytesLen msg
  let __t9 ← tsMul fullBlocks 136
  let __t10 ← tsSub __len8 __t9
  let rem : Nat := __t10
  let tailNums : List Nat := []
  let tailNums ← tsMapRange 136 (fun i => do
    let __ite14 ← if (i < rem) then (do let __t11 ← tsMul fullBlocks 136; let __t12 ← tsAdd __t11 i; let __el13 ← tsBytesGet msg __t12; pure __el13) else (pure 0)
    let base : Nat := __ite14
    let __ite16 ← if (i == rem) then (do let __t15 ← tsBitXor32 base 31; pure __t15) else (pure base)
    let withDomain : Nat := __ite16
    let __ite18 ← if (i == 135) then (do let __t17 ← tsBitXor32 withDomain 128; pure __t17) else (pure withDomain)
    let withFinal : Nat := __ite18
    pure withFinal)
  let __r19 ← tsBytesFromNums tailNums
  let __r20 ← keccakAbsorbBlock hi lo __r19
  let fin : U64State := __r20
  let hi := fin.hi
  let lo := fin.lo
  let outNums : List Nat := []
  let pos : Nat := 0
  let (hi, lo, pos, outNums) ← tsForRange outLen (hi, lo, pos, outNums) (fun (hi, lo, pos, outNums) i => do
    let (hi, lo, pos) ← if (pos == 136) then do
      let __r21 ← keccakPermute hi lo
      let nxt : U64State := __r21
      let hi := nxt.hi
      let lo := nxt.lo
      let pos := 0
      pure (hi, lo, pos)
    else pure (hi, lo, pos)
    let __div22 ← tsDivFloor pos 8
    let lane : Nat := __div22
    let __t23 ← tsMod pos 8
    let bi : Nat := __t23
    let __ite26 ← if (bi < 4) then (do let __el24 ← tsArrGet lo lane; pure __el24) else (do let __el25 ← tsArrGet hi lane; pure __el25)
    let word : Nat := __ite26
    let __t27 ← tsMod bi 4
    let __t28 ← tsMul __t27 8
    let __t29 ← tsUshr32 word __t28
    let __t30 ← tsBitAnd32 __t29 255
    let outNums := outNums ++ [__t30]
    let __t31 ← tsAdd pos 1
    let pos := __t31
    pure (hi, lo, pos, outNums))
  let __r32 ← tsBytesFromNums outNums
  pure __r32

def hmacSha256Core (key : Bytes) (msg : Bytes) : TSM (Bytes) := do
  let __len1 ← tsBytesLen key
  let __ite3 ← if (__len1 > 64) then (do let __r2 ← sha256Core key; pure __r2) else (pure key)
  let k : Bytes := __ite3
  let ipadNums : List Nat := []
  let ipadNums ← tsMapRange 64 (fun i => do
    let __len4 ← tsBytesLen k
    let __ite6 ← if (i < __len4) then (do let __el5 ← tsBytesGet k i; pure __el5) else (pure 0)
    let b : Nat := __ite6
    let __t7 ← tsBitXor32 b 54
    pure __t7)
  let __r8 ← tsBytesFromNums ipadNums
  let __r9 ← tsBytesConcat [__r8, msg]
  let __r10 ← sha256Core __r9
  let inner : Bytes := __r10
  let opadNums : List Nat := []
  let opadNums ← tsMapRange 64 (fun i => do
    let __len11 ← tsBytesLen k
    let __ite13 ← if (i < __len11) then (do let __el12 ← tsBytesGet k i; pure __el12) else (pure 0)
    let b : Nat := __ite13
    let __t14 ← tsBitXor32 b 92
    pure __t14)
  let __r15 ← tsBytesFromNums opadNums
  let __r16 ← tsBytesConcat [__r15, inner]
  let __r17 ← sha256Core __r16
  pure __r17

def hmacSha512Core (key : Bytes) (msg : Bytes) : TSM (Bytes) := do
  let __len1 ← tsBytesLen key
  let __ite3 ← if (__len1 > 128) then (do let __r2 ← sha512Core key; pure __r2) else (pure key)
  let k : Bytes := __ite3
  let ipadNums : List Nat := []
  let ipadNums ← tsMapRange 128 (fun i => do
    let __len4 ← tsBytesLen k
    let __ite6 ← if (i < __len4) then (do let __el5 ← tsBytesGet k i; pure __el5) else (pure 0)
    let b : Nat := __ite6
    let __t7 ← tsBitXor32 b 54
    pure __t7)
  let __r8 ← tsBytesFromNums ipadNums
  let __r9 ← tsBytesConcat [__r8, msg]
  let __r10 ← sha512Core __r9
  let inner : Bytes := __r10
  let opadNums : List Nat := []
  let opadNums ← tsMapRange 128 (fun i => do
    let __len11 ← tsBytesLen k
    let __ite13 ← if (i < __len11) then (do let __el12 ← tsBytesGet k i; pure __el12) else (pure 0)
    let b : Nat := __ite13
    let __t14 ← tsBitXor32 b 92
    pure __t14)
  let __r15 ← tsBytesFromNums opadNums
  let __r16 ← tsBytesConcat [__r15, inner]
  let __r17 ← sha512Core __r16
  pure __r17

def bytesEqualCore (a : Bytes) (b : Bytes) : TSM (Bool) := do
  let __len1 ← tsBytesLen a
  let __len2 ← tsBytesLen b
  if (__len1 != __len2) then do
    pure false
  else do
    let diff : Nat := 0
    let __len3 ← tsBytesLen a
    let diff ← tsForRange __len3 diff (fun diff i => do
      let __el4 ← tsBytesGet a i
      let __el5 ← tsBytesGet b i
      let __t6 ← tsBitXor32 __el4 __el5
      let __t7 ← tsU32BitOr diff __t6
      let __u328 ← tsU32 __t7
      let diff := __u328
      pure diff)
    pure (diff == 0)

end Generated.Primitives
