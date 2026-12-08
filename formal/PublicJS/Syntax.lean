/-!
# PublicJS Deep-Embedded Syntax for Compiled `dist/{params,index}.js`

Fail-closed 1-to-1 AST matching the compiled public API files `dist/params.js` and
`dist/index.js`, including `try/finally`, `throw new TypeError/RangeError`,
default parameter values, `instanceof Uint8Array`, template strings,
`WebAssembly.{Module,Instance}`, `Uint8Array` views, and `randomFillSync`.
-/

namespace PublicJS

inductive PUnOp where
  | logNot
  deriving DecidableEq, Repr

inductive PBinOp where
  | add | sub | mul | div
  | shl
  | eq | neq | lt | gt
  | logAnd | logOr
  deriving DecidableEq, Repr

inductive PErrorKind where
  | typeError
  | rangeError
  deriving DecidableEq, Repr

inductive PExpr where
  | undef
  | num (n : Nat)
  | str (s : String)
  | bool (b : Bool)
  | var (name : String)
  | arr (elems : List PExpr)
  | obj (fields : List (String × PExpr))
  | prop (obj : PExpr) (field : String)
  | index (obj key : PExpr)
  | unop (op : PUnOp) (e : PExpr)
  | binop (op : PBinOp) (l r : PExpr)
  | instanceofBytes (e : PExpr)
  | cond (c t f : PExpr)
  | template (parts : List PExpr)
  | newUint8Array (arg : PExpr)
  | newWasmModule (arg : PExpr)
  | newWasmInstance (arg : PExpr)
  | call (fn : String) (args : List PExpr)
  | mcall (obj : PExpr) (method : String) (args : List PExpr)
  deriving Repr

inductive PStmt where
  | decl (name : String) (init : PExpr)
  | assign (name : String) (val : PExpr)
  | expr (e : PExpr)
  | ifStmt (cond : PExpr) (thn els : List PStmt)
  | whileStmt (cond : PExpr) (body : List PStmt)
  | ret (e : PExpr)
  | throwErr (kind : PErrorKind) (msg : PExpr)
  | tryFinally (body fin : List PStmt)
  deriving Repr

structure PParam where
  name : String
  defaultVal : Option PExpr := none
  deriving Repr

structure PFunc where
  name : String
  params : List PParam
  body : List PStmt
  deriving Repr

structure PConst where
  name : String
  init : PExpr
  deriving Repr

structure PProgram where
  consts : List PConst
  funcs : List PFunc
  deriving Repr

end PublicJS
