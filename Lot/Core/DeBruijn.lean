module

public import Lot.Core.Syntax

@[expose] public section

namespace Lot

mutual
  def Expr.IsWellScoped (depth : Nat) : Expr → Prop
    | .val v => v.IsWellScoped depth
    | .var n => n < depth
    | .app a b | .index a b | .intOp _ a b | .choice a b | .cons a b =>
        a.IsWellScoped depth ∧ b.IsWellScoped depth
    | .fix a | .ref a | .deref a => a.IsWellScoped depth
    | .assign a b => a.IsWellScoped depth ∧ b.IsWellScoped depth
    | .split a b c | .tupleCase a b c =>
        a.IsWellScoped depth ∧ b.IsWellScoped depth ∧ c.IsWellScoped depth
    | .fail => True
    | .choiceSaved σ₀ a b =>
        Value.IsWellScopedList 0 σ₀ ∧ a.IsWellScoped depth ∧ b.IsWellScoped depth
    | .splitSaved σ₀ a b c =>
        Value.IsWellScopedList 0 σ₀ ∧
          a.IsWellScoped depth ∧ b.IsWellScoped depth ∧ c.IsWellScoped depth

  def Value.IsWellScoped (depth : Nat) : Value → Prop
    | .unit | .int _ | .loc _ => True
    | .lam b => b.IsWellScoped (depth + 1)
    | .tuple t => t.IsWellScoped depth

  def Tuple.IsWellScoped (depth : Nat) : Tuple → Prop
    | .nil => True
    | .cons v t => v.IsWellScoped depth ∧ t.IsWellScoped depth

  def Value.IsWellScopedList (depth : Nat) : List Value → Prop
    | [] => True
    | v :: vs => v.IsWellScoped depth ∧ Value.IsWellScopedList depth vs
end

abbrev Expr.IsClosed (e : Expr) : Prop := e.IsWellScoped 0

def shiftIndex (i : Int) (c n : Nat) : Nat :=
  if n < c then n else (Int.ofNat n + i).toNat

mutual
  def Expr.shift (e : Expr) (i : Int) (c : Nat) : Expr :=
    match e with
    | .val v => .val (v.shift i c)
    | .var n => .var (shiftIndex i c n)
    | .app e₁ e₂ => .app (e₁.shift i c) (e₂.shift i c)
    | .fix e₁ => .fix (e₁.shift i c)
    | .intOp op e₁ e₂ => .intOp op (e₁.shift i c) (e₂.shift i c)
    | .index e₁ e₂ => .index (e₁.shift i c) (e₂.shift i c)
    | .fail => .fail
    | .choice e₁ e₂ => .choice (e₁.shift i c) (e₂.shift i c)
    | .split e₁ e₂ e₃ =>
        .split (e₁.shift i c) (e₂.shift i c) (e₃.shift i c)
    | .cons e₁ e₂ => .cons (e₁.shift i c) (e₂.shift i c)
    | .tupleCase e₁ e₂ e₃ =>
        .tupleCase (e₁.shift i c) (e₂.shift i c) (e₃.shift i c)
    | .ref e₁ => .ref (e₁.shift i c)
    | .deref e₁ => .deref (e₁.shift i c)
    | .assign e₁ e₂ => .assign (e₁.shift i c) (e₂.shift i c)
    | .choiceSaved σ₀ e₁ e₂ => .choiceSaved σ₀ (e₁.shift i c) (e₂.shift i c)
    | .splitSaved σ₀ e₁ e₂ e₃ =>
        .splitSaved σ₀ (e₁.shift i c) (e₂.shift i c) (e₃.shift i c)

  def Value.shift (v : Value) (i : Int) (c : Nat) : Value :=
    match v with
    | .unit => .unit
    | .int n => .int n
    | .lam b => .lam (b.shift i (c + 1))
    | .tuple t => .tuple (t.shift i c)
    | .loc ℓ => .loc ℓ

  def Tuple.shift (t : Tuple) (i : Int) (c : Nat) : Tuple :=
    match t with
    | .nil => .nil
    | .cons v t => .cons (v.shift i c) (t.shift i c)
end

mutual
  def Expr.subst (e : Expr) (m : Nat) (s : Expr) : Expr :=
    match e with
    | .val v => .val (v.subst m s)
    | .var n => if n = m then s else .var n
    | .app e₁ e₂ => .app (e₁.subst m s) (e₂.subst m s)
    | .fix e₁ => .fix (e₁.subst m s)
    | .intOp op e₁ e₂ => .intOp op (e₁.subst m s) (e₂.subst m s)
    | .index e₁ e₂ => .index (e₁.subst m s) (e₂.subst m s)
    | .fail => .fail
    | .choice e₁ e₂ => .choice (e₁.subst m s) (e₂.subst m s)
    | .split e₁ e₂ e₃ =>
        .split (e₁.subst m s) (e₂.subst m s) (e₃.subst m s)
    | .cons e₁ e₂ => .cons (e₁.subst m s) (e₂.subst m s)
    | .tupleCase e₁ e₂ e₃ =>
        .tupleCase (e₁.subst m s) (e₂.subst m s) (e₃.subst m s)
    | .ref e₁ => .ref (e₁.subst m s)
    | .deref e₁ => .deref (e₁.subst m s)
    | .assign e₁ e₂ => .assign (e₁.subst m s) (e₂.subst m s)
    | .choiceSaved σ₀ e₁ e₂ => .choiceSaved σ₀ (e₁.subst m s) (e₂.subst m s)
    | .splitSaved σ₀ e₁ e₂ e₃ =>
        .splitSaved σ₀ (e₁.subst m s) (e₂.subst m s) (e₃.subst m s)

  def Value.subst (v : Value) (m : Nat) (s : Expr) : Value :=
    match v with
    | .unit => .unit
    | .int n => .int n
    | .lam b => .lam (b.subst (m + 1) (s.shift 1 0))
    | .tuple t => .tuple (t.subst m s)
    | .loc ℓ => .loc ℓ

  def Tuple.subst (t : Tuple) (m : Nat) (s : Expr) : Tuple :=
    match t with
    | .nil => .nil
    | .cons v t => .cons (v.subst m s) (t.subst m s)
end

def Expr.delay (e : Expr) : Expr := .lam (e.shift 1 0)

def Expr.force (e : Expr) : Expr := .app e .unit

end Lot
