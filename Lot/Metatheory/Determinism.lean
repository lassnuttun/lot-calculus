module

public import Lot.Metatheory.Evaluation

@[expose] public section

namespace Lot

theorem IsReduction.deterministic {c c₁ c₂ : Config}
    (h₁ : IsReduction c c₁) (h₂ : IsReduction c c₂) : c₁ = c₂ := by
  exact Option.some.inj (h₁.step_eq_some.symm.trans h₂.step_eq_some)

end Lot
