module

public import Lot.Core.Syntax

@[expose] public section

namespace Lot

def Expr.IsWellScoped (depth : Nat) : Expr → Prop
  | .var n => n < depth
  | .lam b => b.IsWellScoped (depth + 1)
  | .fix a => a.IsWellScoped depth
  | .app a b | .index a b | .intOp _ a b | .choice a b | .cons a b =>
      a.IsWellScoped depth ∧ b.IsWellScoped depth
  | .split a b c | .tupleCase a b c =>
      a.IsWellScoped depth ∧ b.IsWellScoped depth ∧ c.IsWellScoped depth
  | _ => True

abbrev Expr.IsClosed (e : Expr) : Prop := e.IsWellScoped 0

def shiftIndex (i : Int) (c n : Nat) : Nat :=
  if n < c then n else (Int.ofNat n + i).toNat

def Expr.shift (e : Expr) (i : Int) (c : Nat) : Expr :=
  match e with
  | .unit => .unit
  | .int n => .int n
  | .intOp op e₁ e₂ => .intOp op (e₁.shift i c) (e₂.shift i c)
  | .var n => .var (shiftIndex i c n)
  | .lam e₁ => .lam (e₁.shift i (c + 1))
  | .app e₁ e₂ => .app (e₁.shift i c) (e₂.shift i c)
  | .fix e₁ => .fix (e₁.shift i c)
  | .index e₁ e₂ => .index (e₁.shift i c) (e₂.shift i c)
  | .fail => .fail
  | .nil => .nil
  | .choice e₁ e₂ => .choice (e₁.shift i c) (e₂.shift i c)
  | .split e₁ e₂ e₃ =>
      .split (e₁.shift i c) (e₂.shift i c) (e₃.shift i c)
  | .cons e₁ e₂ => .cons (e₁.shift i c) (e₂.shift i c)
  | .tupleCase e₁ e₂ e₃ =>
      .tupleCase (e₁.shift i c) (e₂.shift i c) (e₃.shift i c)

def Expr.subst (e : Expr) (m : Nat) (s : Expr) : Expr :=
  match e with
  | .unit => .unit
  | .int n => .int n
  | .intOp op e₁ e₂ => .intOp op (e₁.subst m s) (e₂.subst m s)
  | .var n => if n = m then s else .var n
  | .lam e₁ => .lam (e₁.subst (m + 1) (s.shift 1 0))
  | .app e₁ e₂ => .app (e₁.subst m s) (e₂.subst m s)
  | .fix e₁ => .fix (e₁.subst m s)
  | .index e₁ e₂ => .index (e₁.subst m s) (e₂.subst m s)
  | .fail => .fail
  | .nil => .nil
  | .choice e₁ e₂ => .choice (e₁.subst m s) (e₂.subst m s)
  | .split e₁ e₂ e₃ =>
      .split (e₁.subst m s) (e₂.subst m s) (e₃.subst m s)
  | .cons e₁ e₂ => .cons (e₁.subst m s) (e₂.subst m s)
  | .tupleCase e₁ e₂ e₃ =>
      .tupleCase (e₁.subst m s) (e₂.subst m s) (e₃.subst m s)

def Expr.delay (e : Expr) : Expr := .lam (e.shift 1 0)

def Expr.force (e : Expr) : Expr := .app e .unit

end Lot
