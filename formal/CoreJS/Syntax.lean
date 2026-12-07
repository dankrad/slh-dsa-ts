/-!
# CoreJS Deep-Embedded JavaScript AST

Exact 1-to-1 syntax tree for the compiled JavaScript modules \`dist/params.js\`,
\`dist/primitives.js\`, and \`dist/core.js\`. Produced by the syntax-only dumper
\`formal/extract/dump-js-ast.mjs\` with zero semantic lowering.
-/

namespace CoreJS

inductive BinOp where
  | add | sub | mul | div | mod
  | shl | shr | ushr
  | bitAnd | bitOr | bitXor
  | eq | neq | lt | gt
  deriving DecidableEq, Repr

inductive UnOp where
  | bitNot | logNot
  deriving DecidableEq, Repr

inductive Expr where
  | num   (n : Nat)
  | big   (n : Nat)
  | str   (s : String)
  | bool  (b : Bool)
  | null
  | var   (name : String)
  | arr   (elems : List Expr)
  | obj   (fields : List (String × Expr))
  | prop  (recv : Expr) (field : String)
  | index (recv : Expr) (idx : Expr)
  | unop  (op : UnOp) (e : Expr)
  | binop (op : BinOp) (lhs rhs : Expr)
  | cond  (c t f : Expr)
  | call  (fn : String) (args : List Expr)
  | mcall (recv : Expr) (method : String) (args : List Expr)
  deriving Repr

inductive Stmt where
  | decl      (name : String) (init : Expr)
  | assign    (name : String) (rhs : Expr)
  | push      (arrName : String) (elem : Expr)
  | ifStmt    (cond : Expr) (thenB : List Stmt) (elseB : List Stmt)
  | forRange  (idxVar : String) (bound : Expr) (body : List Stmt)
  | whileStmt (cond : Expr) (body : List Stmt)
  | ret       (e : Expr)
  deriving Repr

structure ConstDef where
  name : String
  init : Expr
  deriving Repr

structure FnDef where
  name   : String
  params : List String
  body   : List Stmt
  deriving Repr

structure Program where
  consts : List ConstDef
  fns    : List FnDef
  deriving Repr

end CoreJS

