module

public import Lot.Metatheory.Evaluation

@[expose] public section

namespace Lot

theorem IsReduction.deterministic {e e₁ e₂ : Expr}
    (h₁ : IsReduction e e₁) (h₂ : IsReduction e e₂) : e₁ = e₂ := by
  exact Option.some.inj (h₁.step_eq_some.symm.trans h₂.step_eq_some)

end Lot
