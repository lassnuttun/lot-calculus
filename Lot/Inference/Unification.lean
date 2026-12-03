module

public import Lot.Inference.Constraints
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace Lot

def Constraints.vars : Constraints → Finset Nat
  | [] => ∅
  | (τ₁, τ₂) :: (C : Constraints) => τ₁.vars ∪ τ₂.vars ∪ C.vars

def Ty.size : Ty → Nat
  | .int | .unit | .tvar _ => 1
  | .arrow τ₁ τ₂ => τ₁.size + τ₂.size + 1
  | .list τ | .ref τ => τ.size + 1

def Constraints.size : Constraints → Nat
  | [] => 0
  | (τ₁, τ₂) :: (C : Constraints) => τ₁.size + τ₂.size + C.size

theorem Ty.size_pos (τ : Ty) : 0 < τ.size := by
  cases τ <;> simp [Ty.size]

theorem Ty.vars_subst_single {α : Nat} {τ : Ty} (hα : α ∉ τ.vars) (τ' : Ty) :
    (τ'.subst (.single α τ)).vars ⊆ (τ'.vars ∪ τ.vars).erase α := by
  induction τ' with
  | tvar β => grind [Ty.subst, Ty.vars, TySubst.single]
  | _ => grind [Ty.subst, Ty.vars]

theorem Constraints.vars_subst_single {α : Nat} {τ : Ty} (hα : α ∉ τ.vars) (C : Constraints) :
    (C.subst (.single α τ)).vars ⊆ (C.vars ∪ τ.vars).erase α := by
  induction C with
  | nil => simp [Constraints.subst, Constraints.vars]
  | cons c C ih =>
    have h₁ := Ty.vars_subst_single hα c.1
    have h₂ := Ty.vars_subst_single hα c.2
    grind [Constraints.subst, Constraints.vars]

abbrev Constraints.Decreases (C' C : Constraints) : Prop :=
  Prod.Lex (· < ·) (· < ·) (C'.vars.card, C'.size) (C.vars.card, C.size)

theorem Constraints.Decreases.of_size {C' C : Constraints} (hv : C'.vars ⊆ C.vars)
    (hs : C'.size < C.size) : C'.Decreases C := by
  rcases (Finset.card_le_card hv).lt_or_eq with h | h
  · exact .left _ _ h
  · rw [Constraints.Decreases, h]
    exact .right _ hs

theorem Constraints.Decreases.of_tvar {α : Nat} {τ : Ty} {C C' : Constraints} (hα : α ∉ τ.vars)
    (h : C'.vars = insert α (τ.vars ∪ C.vars)) :
    (C.subst (.single α τ)).Decreases C' := by
  have hs := Constraints.vars_subst_single hα C
  have hC : α ∉ (C.subst (.single α τ)).vars := by grind
  have hC' : α ∈ C'.vars := by grind
  exact .left _ _ (Finset.card_lt_card ⟨by grind, fun hsub => hC (hsub hC')⟩)

def unify : Constraints → Option TySubst
  | [] => some .empty
  | (τ₁, τ₂) :: (C : Constraints) =>
      if τ₁ = τ₂ then unify C
      else match τ₁, τ₂ with
        | .tvar α, τ | τ, .tvar α =>
            if α ∈ τ.vars then none
            else do
              let s ← unify (C.subst (.single α τ))
              return (TySubst.single α τ).andThen s
        | .arrow τ₁ τ₂, .arrow τ₁' τ₂' => unify ((τ₁, τ₁') :: (τ₂, τ₂') :: C)
        | .list τ, .list τ' | .ref τ, .ref τ' => unify ((τ, τ') :: C)
        | _, _ => none
termination_by C => (C.vars.card, C.size)
decreasing_by
  · have h := τ₁.size_pos
    exact Constraints.Decreases.of_size (by grind [Constraints.vars]) (by grind [Constraints.size])
  · next h => exact Constraints.Decreases.of_tvar h (by grind [Constraints.vars, Ty.vars])
  · next h => exact Constraints.Decreases.of_tvar h (by grind [Constraints.vars, Ty.vars])
  all_goals
    apply Constraints.Decreases.of_size <;>
      grind [Constraints.vars, Constraints.size, Ty.vars, Ty.size]

end Lot
