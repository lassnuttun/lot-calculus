module

public import Lot.Core.Reduction

@[expose] public section

namespace Lot

theorem IsValue.not_reduction {e e' : Expr}
    (h : IsValue e) : ¬ IsReduction e e' := by
  sorry

end Lot
