import Lot.Library.Control
import Lot.Examples.ReductionTactics

namespace Lot.Examples.Recursion

/-- fact ≔ fix (λf. λn. if (n == 0) then 1 else n * f (n - 1)) -/
def fact : Expr :=
  .fix (.lam (.lam (ifThenElse
    (.app (.lam (Expr.delay (.int 1))) (.intOp .eq (.var 0) (.int 0)))
    (.intOp .mul (.var 0) (.app (.var 1) (.intOp .sub (.var 0) (.int 1)))))))

-- fact 3 → 6
example : IsMultiReduction (.app fact (.int 3)) (.int 6) := by
  dsimp [fact, ifThenElse, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- fact (2 | 3) → 2 | 6
-- Each argument result gets its own recursive computation.
example : IsMultiReduction (.app fact (.choice (.int 2) (.int 3)))
    (.choice (.int 2) (.int 6)) := by
  dsimp [fact, ifThenElse, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- fix fail → fail
-- Without a function there is no fixed point.
example : IsMultiReduction (.fix .fail) .fail := by
  derive_result

end Lot.Examples.Recursion
