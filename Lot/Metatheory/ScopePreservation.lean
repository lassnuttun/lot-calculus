module

public import Lot.Core.Reduction

@[expose] public section

namespace Lot

theorem IsMultiReduction.preservesClosed {e e' : Expr}
    (h : IsMultiReduction e e') (he : e.IsClosed) : e'.IsClosed := by
  sorry

end Lot
