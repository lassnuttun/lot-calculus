module

public import Lot.Core.Reduction

@[expose] public section

namespace Lot

theorem IsReduction.preservesClosed {e e' : Expr}
    (h : IsReduction e e') (he : e.IsClosed) : e'.IsClosed := by
  sorry

end Lot
