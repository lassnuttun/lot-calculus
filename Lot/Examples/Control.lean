import Lot.Library.Derived
import Lot.Examples.ReductionTactics

namespace Lot.Examples.Control

-- split fail (λu. 9) (λx. λtail. x) → 9
-- If the computation produces no results, split calls the failure handler.
theorem ex1 : Evaluates
    (.split .fail (.lam (.int 9)) (.lam (.lam (.var 1))), [])
    (.int 9, []) := by
  derive_result

-- split 1 (λu. 9) (λx. λtail. x) → 1
-- If the computation produces one result, split passes it to the success handler.
theorem ex2 : Evaluates
    (.split (.int 1) (.lam (.int 9)) (.lam (.lam (.var 1))), [])
    (.int 1, []) := by
  derive_result

-- split 1 (λu. 9) (λx. λtail. tail ()) → fail
-- Calling the tail after the only result produces fail.
theorem ex3 : Evaluates
    (.split (.int 1) (.lam (.int 9)) (.lam (.lam (Expr.force (.var 0)))), [])
    (.fail, []) := by
  dsimp [Expr.force]
  derive_result

-- split (1 | rest) (λu. fail) (λx. λtail. x) → 1
-- The handler can discard any remaining computation without evaluating it.
theorem ex4 (rest : Expr) : Evaluates
    (.split (.choice (.int 1) rest) (.lam .fail) (.lam (.lam (.var 1))), [])
    (.int 1, []) := by
  derive_result

-- split (1 | (2 + 3)) (λu. fail) (λx. λtail. tail ()) → 5
-- Calling the remaining thunk continues the computation after the first result.
theorem ex5 : Evaluates
    (.split (.choice (.int 1) (.intOp .add (.int 2) (.int 3)))
      (.lam .fail) (.lam (.lam (Expr.force (.var 0)))), [])
    (.int 5, []) := by
  dsimp [Expr.force]
  derive_result

-- all (split (1 | (2 + 3)) (λu. fail) (λx. λtail. tail () | tail ())) → [5, 5]
-- A split tail is an ordinary thunk and can be called more than once.
theorem ex6 : Evaluates
    (all (.split (.choice (.int 1) (.intOp .add (.int 2) (.int 3)))
      (.lam .fail) (.lam (.lam (
        .choice (Expr.force (.var 0)) (Expr.force (.var 0)))))), [])
    (.tuple (.cons (.int 5) (.cons (.int 5) .nil)), []) := by
  dsimp [all, forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- if (0 == 0) then 7 else 9 → 7
-- The result 0 counts as success.
theorem ex7 : Evaluates
    (ifThenElse [.expr (.intOp .eq (.int 0) (.int 0))] (.int 7) (.int 9), [])
    (.int 7, []) := by
  dsimp [ifThenElse, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- if (0 == 1) then 7 else 9 → 9
-- If the condition produces no results, if evaluates the else branch.
theorem ex8 : Evaluates
    (ifThenElse [.expr (.intOp .eq (.int 0) (.int 1))] (.int 7) (.int 9), [])
    (.int 9, []) := by
  dsimp [ifThenElse, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- if (x = 1 | 2) then (x > 1) else 9 → fail
-- The condition first binds x = 1. The then branch fails, and if stops.
theorem ex9 : Evaluates
    (ifThenElse [.bind (.choice (.int 1) (.int 2))]
      (.intOp .gt (.var 0) (.int 1)) (.int 9), [])
    (.fail, []) := by
  dsimp [ifThenElse, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- for (x = 1 | 2) do x → [1, 2]
-- The loop collects the two results into a tuple.
theorem ex10 : Evaluates
    (forLoop [.bind (.choice (.int 1) (.int 2))] (.var 0), [])
    (.tuple (.cons (.int 1) (.cons (.int 2) .nil)), []) := by
  dsimp [forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- for (x = [1, 2]) do x → [[1, 2]]
-- A tuple is one result.
theorem ex11 : Evaluates
    (forLoop [.bind (.cons (.int 1) (.cons (.int 2) .nil))] (.var 0), [])
    (.tuple (.cons (.tuple (.cons (.int 1) (.cons (.int 2) .nil))) .nil), []) := by
  dsimp [forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- for (x = []) do x → [[]]
-- An empty tuple is still one result.
theorem ex12 : Evaluates
    (forLoop [.bind .nil] (.var 0), [])
    (.tuple (.cons (.tuple .nil) .nil), []) := by
  dsimp [forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- for (x = fail) do x → []
-- The generator produces no results, so the loop returns an empty tuple.
theorem ex13 : Evaluates
    (forLoop [.bind .fail] (.var 0), [])
    (.nil, []) := by
  dsimp [forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

/-- Bind x to each successful result of (1 | 2 | 3) > 1.
successfulValues = (x = (1 | 2 | 3) > 1)
-/
def successfulValues : List Clause :=
  [.bind (.intOp .gt (.choice (.int 1) (.choice (.int 2) (.int 3))) (.int 1))]

-- if (x = (1 | 2 | 3) > 1) then x else 0 → 2
theorem ex14 : Evaluates
    (ifThenElse successfulValues (.var 0) (.int 0), [])
    (.int 2, []) := by
  dsimp [successfulValues, ifThenElse, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift,
    shiftIndex]
  derive_result

-- for (x = (1 | 2 | 3) > 1) do x → [2, 3]
theorem ex15 : Evaluates
    (forLoop successfulValues (.var 0), [])
    (.tuple (.cons (.int 2) (.cons (.int 3) .nil)), []) := by
  dsimp [successfulValues, forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift,
    shiftIndex]
  derive_result

-- for (x = 1 | 2; x > 1) do x → [2]
-- A failing generator path is skipped.
theorem ex16 : Evaluates
    (forLoop [.bind (.choice (.int 1) (.int 2)), .expr (.intOp .gt (.var 0) (.int 1))]
      (.var 0), [])
    (.tuple (.cons (.int 2) .nil), []) := by
  dsimp [forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- for (x = 1 | 2) do (x > 1) → fail
-- The same check in the body fails the loop.
theorem ex17 : Evaluates
    (forLoop [.bind (.choice (.int 1) (.int 2))] (.intOp .gt (.var 0) (.int 1)), [])
    (.fail, []) := by
  dsimp [forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- for (x = 1 | 2 | 3; y = 1 | 2 | 3; x < y) do [x, y] → [[1, 2], [1, 3], [2, 3]]
-- The loop goes through all combinations of x and y.
theorem ex18 : Evaluates
    (forLoop [
        .bind (.choice (.int 1) (.choice (.int 2) (.int 3))),
        .bind (.choice (.int 1) (.choice (.int 2) (.int 3))),
        .expr (.intOp .lt (.var 1) (.var 0))]
      (.cons (.var 1) (.cons (.var 0) .nil)), [])
    (.tuple (.cons (.tuple (.cons (.int 1) (.cons (.int 2) .nil)))
      (.cons (.tuple (.cons (.int 1) (.cons (.int 3) .nil)))
        (.cons (.tuple (.cons (.int 2) (.cons (.int 3) .nil))) .nil))), []) := by
  dsimp [forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- if (x = 1 | 2; y = x + 2; y == 4) then [x, y] else [] → [2, 4]
-- When a later clause fails, the next value of an earlier variable is used.
theorem ex19 : Evaluates
    (ifThenElse [
        .bind (.choice (.int 1) (.int 2)),
        .bind (.intOp .add (.var 0) (.int 2)),
        .expr (.intOp .eq (.var 0) (.int 4))]
      (.cons (.var 1) (.cons (.var 0) .nil))
      .nil, [])
    (.tuple (.cons (.int 2) (.cons (.int 4) .nil)), []) := by
  dsimp [ifThenElse, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- all (for (x = 1 | 2) do (x | x + 10)) → [[1, 2], [1, 12], [11, 2], [11, 12]]
-- Each successful body contributes one position to each tuple combination.
theorem ex20 : Evaluates
    (all (forLoop [.bind (.choice (.int 1) (.int 2))]
      (.choice (.var 0) (.intOp .add (.var 0) (.int 10)))), [])
    (.tuple (.cons (.tuple (.cons (.int 1) (.cons (.int 2) .nil)))
      (.cons (.tuple (.cons (.int 1) (.cons (.int 12) .nil)))
        (.cons (.tuple (.cons (.int 11) (.cons (.int 2) .nil)))
          (.cons (.tuple (.cons (.int 11) (.cons (.int 12) .nil))) .nil)))), []) := by
  dsimp [all, forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

end Lot.Examples.Control
