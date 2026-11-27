module

public import Std

@[expose] public section

namespace Lot

inductive IntOp where
  | add | sub | mul
  | eq | ne | lt | le | gt | ge

mutual
  inductive Value where
    | unit : Value
    | int : Int → Value
    | lam : Expr → Value
    | tuple : Tuple → Value
    | loc : Nat → Value

  inductive Tuple where
    | nil : Tuple
    | cons : Value → Tuple → Tuple

  inductive Expr where
    | val : Value → Expr
    | var : Nat → Expr
    | app : Expr → Expr → Expr
    | fix : Expr → Expr
    | intOp : IntOp → Expr → Expr → Expr
    | index : Expr → Expr → Expr
    | fail : Expr
    | choice : Expr → Expr → Expr
    | split : Expr → Expr → Expr → Expr
    | cons : Expr → Expr → Expr
    | tupleCase : Expr → Expr → Expr → Expr
    | ref : Expr → Expr
    | deref : Expr → Expr
    | assign : Expr → Expr → Expr
    | choiceSaved : List Value → Expr → Expr → Expr
    | splitSaved : List Value → Expr → Expr → Expr → Expr
end

abbrev Store := List Value

abbrev Expr.unit : Expr := .val .unit
abbrev Expr.int (n : Int) : Expr := .val (.int n)
abbrev Expr.lam (body : Expr) : Expr := .val (.lam body)
abbrev Expr.tuple (t : Tuple) : Expr := .val (.tuple t)
abbrev Expr.nil : Expr := .tuple .nil
abbrev Expr.loc (ℓ : Nat) : Expr := .val (.loc ℓ)

abbrev Expr.id : Expr := .lam (.var 0)

end Lot
