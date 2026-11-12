module

public import Std

@[expose] public section

namespace Lot

mutual
  inductive Expr where
    | var : Nat → Expr
    | val : Value → Expr
    | app : Expr → Expr → Expr
    | fail : Expr
    | choice : Expr → Expr → Expr
    | split : Expr → Expr → Expr → Expr
    deriving DecidableEq, Repr
  inductive Value where
    | lam : Expr → Value
    deriving DecidableEq, Repr
end

abbrev Value.id : Value := .lam (.var 0)

end Lot
