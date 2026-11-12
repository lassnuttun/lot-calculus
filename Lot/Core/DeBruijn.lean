module

public import Lot.Core.Syntax

@[expose] public section

namespace Lot

mutual
  def Expr.IsWellScoped (depth : Nat) : Expr → Prop
    | .var i => i < depth
    | .val v => v.IsWellScoped depth
    | .app f a | .choice f a => f.IsWellScoped depth ∧ a.IsWellScoped depth
    | .fail => True
    | .split e f g => e.IsWellScoped depth ∧ f.IsWellScoped depth ∧ g.IsWellScoped depth
  def Value.IsWellScoped (depth : Nat) : Value → Prop
    | .lam body => body.IsWellScoped (depth + 1)
end

abbrev Expr.IsClosed (e : Expr) : Prop := e.IsWellScoped 0

def shiftIndex (i : Int) (c n : Nat) : Nat :=
  if n < c then n else (Int.ofNat n + i).toNat

mutual
  def Expr.shift (e : Expr) (i : Int) (c : Nat) : Expr :=
    match e with
    | .var n => .var (shiftIndex i c n)
    | .val v => .val (v.shift i c)
    | .app f a => .app (f.shift i c) (a.shift i c)
    | .fail => .fail
    | .choice a b => .choice (a.shift i c) (b.shift i c)
    | .split e f g => .split (e.shift i c) (f.shift i c) (g.shift i c)
  def Value.shift (v : Value) (i : Int) (c : Nat) : Value :=
    match v with
    | .lam body => .lam (body.shift i (c + 1))
end

mutual
  def Expr.subst (e : Expr) (m : Nat) (s : Expr) : Expr :=
    match e with
    | .var n => if n = m then s else .var n
    | .val v => .val (v.subst m s)
    | .app f a => .app (f.subst m s) (a.subst m s)
    | .fail => .fail
    | .choice a b => .choice (a.subst m s) (b.subst m s)
    | .split e f g => .split (e.subst m s) (f.subst m s) (g.subst m s)
  def Value.subst (v : Value) (m : Nat) (s : Expr) : Value :=
    match v with
    | .lam body => .lam (body.subst (m + 1) (s.shift 1 0))
end

end Lot
