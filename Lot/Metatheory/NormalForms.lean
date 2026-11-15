module

public import Lot.Core.Reduction

@[expose] public section

namespace Lot

def Expr.IsNormalForm (e : Expr) : Prop :=
  ∀ e', ¬ IsReduction e e'

theorem IsValue.not_reduction {e e' : Expr}
    (h : IsValue e) : ¬ IsReduction e e' := by
  sorry

theorem IsMultiReduction.normalForm_unique {e n₁ n₂ : Expr}
    (h₁ : IsMultiReduction e n₁) (h₂ : IsMultiReduction e n₂)
    (hn₁ : n₁.IsNormalForm) (hn₂ : n₂.IsNormalForm) : n₁ = n₂ := by
  sorry

end Lot
