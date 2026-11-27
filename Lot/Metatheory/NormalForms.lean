module

public import Lot.Metatheory.Determinism

@[expose] public section

namespace Lot

def Config.IsNormalForm (c : Config) : Prop :=
  ∀ c', ¬ IsReduction c c'

theorem IsHeadForm.isNormalForm {e : Expr} (h : IsHeadForm e) (σ : Store) :
    Config.IsNormalForm (e, σ) := by
  intro c' hr
  have := hr.step_eq_some
  rw [h.step_eq_none σ] at this
  contradiction

theorem IsMultiReduction.normalForm_unique {c n₁ n₂ : Config}
    (h₁ : IsMultiReduction c n₁) (h₂ : IsMultiReduction c n₂)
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
