module

public import Lot.Core.Syntax
public import Lot.Typing.Types

@[expose] public section

namespace Lot

abbrev Constraint := Ty × Ty

abbrev Constraints := List Constraint

def Constraints.subst (s : TySubst) (C : Constraints) : Constraints :=
  C.map fun (τ₁, τ₂) => (τ₁.subst s, τ₂.subst s)

def TySubst.Solves (s : TySubst) (C : Constraints) : Prop :=
  ∀ c ∈ C, c.1.subst s = c.2.subst s

mutual
  def Expr.constraints (Γ : TyCtx) (n : Nat) : Expr → Option (Ty × Constraints × Nat)
    | .val v => v.constraints Γ n
    | .var x => do
        let τ ← Γ[x]?
        return (τ, [], n)
    | .app e₁ e₂ => do
        let (τ₁, C₁, n₁) ← e₁.constraints Γ n
        let (τ₂, C₂, n₂) ← e₂.constraints Γ n₁
        return (.tvar n₂, (τ₁, .arrow τ₂ (.tvar n₂)) :: (C₁ ++ C₂), n₂ + 1)
    | .fix e => do
        let (τ, C, n₁) ← e.constraints Γ n
        return (.tvar n₁, (τ, .arrow (.tvar n₁) (.tvar n₁)) :: C, n₁ + 1)
    | .intOp _ e₁ e₂ => do
        let (τ₁, C₁, n₁) ← e₁.constraints Γ n
        let (τ₂, C₂, n₂) ← e₂.constraints Γ n₁
        return (.int, (τ₁, .int) :: (τ₂, .int) :: (C₁ ++ C₂), n₂)
    | .index e₁ e₂ => do
        let (τ₁, C₁, n₁) ← e₁.constraints Γ n
        let (τ₂, C₂, n₂) ← e₂.constraints Γ n₁
        return (.tvar n₂, (τ₁, .list (.tvar n₂)) :: (τ₂, .int) :: (C₁ ++ C₂), n₂ + 1)
    | .cons e₁ e₂ => do
        let (τ₁, C₁, n₁) ← e₁.constraints Γ n
        let (τ₂, C₂, n₂) ← e₂.constraints Γ n₁
        return (.list τ₁, (τ₂, .list τ₁) :: (C₁ ++ C₂), n₂)
    | .ref e => do
        let (τ, C, n₁) ← e.constraints Γ n
        return (.ref τ, C, n₁)
    | .deref e => do
        let (τ, C, n₁) ← e.constraints Γ n
        return (.tvar n₁, (τ, .ref (.tvar n₁)) :: C, n₁ + 1)
    | .assign e₁ e₂ => do
        let (τ₁, C₁, n₁) ← e₁.constraints Γ n
        let (τ₂, C₂, n₂) ← e₂.constraints Γ n₁
        return (.unit, (τ₁, .ref τ₂) :: (C₁ ++ C₂), n₂)
    | .fail => some (.tvar n, [], n + 1)
    | .choice e₁ e₂ => do
        let (τ₁, C₁, n₁) ← e₁.constraints Γ n
        let (τ₂, C₂, n₂) ← e₂.constraints Γ n₁
        return (τ₁, (τ₁, τ₂) :: (C₁ ++ C₂), n₂)
    | .split e f g => do
        let (τ₁, C₁, n₁) ← e.constraints Γ n
        let (τ₂, C₂, n₂) ← f.constraints Γ n₁
        let (τ₃, C₃, n₃) ← g.constraints Γ n₂
        return (.tvar n₃,
          (τ₂, .arrow .unit (.tvar n₃)) ::
          (τ₃, .arrow τ₁ (.arrow (.arrow .unit τ₁) (.tvar n₃))) ::
          (C₁ ++ C₂ ++ C₃), n₃ + 1)
    | .choiceSaved .. | .splitSaved .. => none

  def Value.constraints (Γ : TyCtx) (n : Nat) : Value → Option (Ty × Constraints × Nat)
    | .unit => some (.unit, [], n)
    | .int _ => some (.int, [], n)
    | .lam e => do
        let (τ, C, n₁) ← e.constraints (.tvar n :: Γ) (n + 1)
        return (.arrow (.tvar n) τ, C, n₁)
    | .tuple t => t.constraints Γ n
    | .loc _ => none

  def Tuple.constraints (Γ : TyCtx) (n : Nat) : Tuple → Option (Ty × Constraints × Nat)
    | .nil => some (.list (.tvar n), [], n + 1)
    | .cons v t => do
        let (τ₁, C₁, n₁) ← v.constraints Γ n
        let (τ₂, C₂, n₂) ← t.constraints Γ n₁
        return (.list τ₁, (τ₂, .list τ₁) :: (C₁ ++ C₂), n₂)
end

end Lot
