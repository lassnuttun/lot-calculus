module

public import Std

@[expose] public section

namespace Lot

mutual
  inductive Expr where
    | var : Nat → Expr
    | atom : Atom → Expr
    | app : Expr → Expr → Expr
    | fail : Expr
    | choice : Expr → Expr → Expr
    | split : Expr → Expr → Expr → Expr
    deriving DecidableEq, Repr
  inductive Atom where
    | lam : Expr → Atom
    deriving DecidableEq, Repr
end

abbrev Atom.id : Atom := .lam (.var 0)

end Lot
