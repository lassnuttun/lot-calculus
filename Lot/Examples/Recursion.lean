import Lot.Library.Derived
import Lot.Examples.ReductionTactics

namespace Lot.Examples.Recursion

/-- fact ≔ fix (λf. λn. if (n == 0) then 1 else n * f (n - 1)) -/
def fact : Expr :=
  .fix (.lam (.lam (ifThenElse [.expr (.intOp .eq (.var 0) (.int 0))]
    (.int 1)
    (.intOp .mul (.var 0) (.app (.var 1) (.intOp .sub (.var 0) (.int 1)))))))

-- fact 3 → 6
theorem ex1 : Evaluates
    (.app fact (.int 3), [])
    (.int 6, []) := by
  dsimp [fact, ifThenElse, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- all (fact (2 | 3)) → [2, 6]
-- Each argument result gets its own recursive computation.
theorem ex2 : Evaluates
    (all (.app fact (.choice (.int 2) (.int 3))), [])
    (.tuple (.cons (.int 2) (.cons (.int 6) .nil)), []) := by
  dsimp [fact, all, ifThenElse, forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift,
    shiftIndex]
  derive_result

/-- Add the elements of a tuple.
sum ≔ λxs. (fix (λgo. λi. if (x = xs[i]) then x + go (i + 1) else 0)) 0
-/
def sum : Expr :=
  .lam (.app
    (.fix (.lam (.lam (ifThenElse [.bind (.index (.var 2) (.var 0))]
      (.intOp .add (.var 0) (.app (.var 2) (.intOp .add (.var 1) (.int 1))))
      (.int 0)))))
    (.int 0))

-- sum [1, 2, 3] → 6
-- The recursion ends when the index is out of range.
theorem ex3 : Evaluates
    (.app sum (.cons (.int 1) (.cons (.int 2) (.cons (.int 3) .nil))), [])
    (.int 6, []) := by
  dsimp [sum, ifThenElse, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- fix fail → fail
-- Without a function there is no fixed point.
theorem ex4 : Evaluates
    (.fix .fail, [])
    (.fail, []) := by
  derive_result

end Lot.Examples.Recursion
