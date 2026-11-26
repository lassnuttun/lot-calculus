module

public import Std

@[expose] public section

namespace Lot

inductive IntOp where
  | add | sub | mul
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

inductive Expr where
  | unit : Expr
  | int : Int → Expr
  | intOp : IntOp → Expr → Expr → Expr
  | var : Nat → Expr
  | lam : Expr → Expr
  | app : Expr → Expr → Expr
  | fix : Expr → Expr
  | index : Expr → Expr → Expr
  | fail : Expr
  | choice : Expr → Expr → Expr
  | split : Expr → Expr → Expr → Expr
  | nil : Expr
  | cons : Expr → Expr → Expr
  | tupleCase : Expr → Expr → Expr → Expr
  deriving DecidableEq, Repr

abbrev Expr.id : Expr := .lam (.var 0)

end Lot
