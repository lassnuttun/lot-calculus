module

public import Lot.Core.Reduction

@[expose] public section

namespace Lot

theorem IsReduction.deterministic {e e₁ e₂ : Expr}
    (h₁ : IsReduction e e₁) (h₂ : IsReduction e e₂) : e₁ = e₂ := by
  sorry

end Lot
