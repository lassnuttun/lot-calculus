module

public import Lot.Metatheory.Determinism

@[expose] public section

namespace Lot

def Expr.IsNormalForm (e : Expr) : Prop :=
  ∀ e', ¬ IsReduction e e'

theorem IsSuccess.step_eq_none {e : Expr} (h : IsSuccess e) : e.step = none := by
  induction h with
  | single h => exact h.step_eq_none
  | choice h t ih =>
    rw [Expr.step_choice h]
    rename_i v tail
    have ht : tail ≠ Expr.fail := by
      intro he
      cases t <;> first | exact (‹IsSingle _›.ne_fail he) | contradiction
    simp [ht, ih]

theorem IsValue.isNormalForm {e : Expr} (h : IsValue e) : e.IsNormalForm := by
  intro e' hr
  have hs : e.step = none := by
    cases h with
    | fail => rfl
    | success h => exact h.step_eq_none
  have := hr.step_eq_some
  rw [hs] at this
  contradiction

theorem IsMultiReduction.normalForm_unique {e n₁ n₂ : Expr}
    (h₁ : IsMultiReduction e n₁) (h₂ : IsMultiReduction e n₂)
    (hn₁ : n₁.IsNormalForm) (hn₂ : n₂.IsNormalForm) : n₁ = n₂ := by
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases h₂.cases_head with heq | ⟨_, h, _⟩
    · exact heq
    · exact (hn₁ _ h).elim
  | @head a b hab _ ih =>
    rcases h₂.cases_head with heq | ⟨c, hac, hcn⟩
    · subst heq
      exact (hn₂ _ hab).elim
    · have heq := hab.deterministic hac
      subst heq
      exact ih hcn

end Lot
