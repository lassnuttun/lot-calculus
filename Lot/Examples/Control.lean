import Lot.Library.Control
import Lot.Examples.ReductionTactics

namespace Lot.Examples.Control

-- split fail (λu. 9) (λx. λtail. x) → 9
-- If the computation produces no results, split calls the failure handler.
example : IsMultiReduction
    (.split .fail (.lam (.int 9)) (.lam (.lam (.var 1)))) (.int 9) := by
  derive_result

-- split 1 (λu. 9) (λx. λtail. x) → 1
-- If the computation produces one result, split passes it to the success handler.
example : IsMultiReduction
    (.split (.int 1) (.lam (.int 9)) (.lam (.lam (.var 1)))) (.int 1) := by
  derive_result

-- split 1 (λu. 9) (λx. λtail. tail ()) → fail
-- Calling the tail after the only result produces fail.
example : IsMultiReduction
    (.split (.int 1) (.lam (.int 9)) (.lam (.lam (Expr.force (.var 0))))) .fail := by
  dsimp [Expr.force]
  derive_result

-- split (1 | rest) (λu. fail) (λx. λtail. x) → 1
-- The handler can discard any remaining computation without evaluating it.
example (rest : Expr) : IsMultiReduction
    (.split (.choice (.int 1) rest) (.lam .fail) (.lam (.lam (.var 1))))
    (.int 1) := by
  derive_result

-- split (1 | (2 + 3)) (λu. fail) (λx. λtail. tail ()) → 5
-- Calling the remaining thunk continues the computation after the first result.
example : IsMultiReduction
    (.split (.choice (.int 1) (.intOp .add (.int 2) (.int 3)))
      (.lam .fail) (.lam (.lam (Expr.force (.var 0)))))
    (.int 5) := by
  dsimp [Expr.force]
  derive_result

-- split (1 | (2 + 3)) (λu. fail) (λx. λtail. tail () | tail ()) → 5 | 5
-- A split tail is an ordinary thunk and can be called more than once.
example : IsMultiReduction
    (.split (.choice (.int 1) (.intOp .add (.int 2) (.int 3)))
      (.lam .fail) (.lam (.lam (
        .choice (Expr.force (.var 0)) (Expr.force (.var 0))))))
    (.choice (.int 5) (.int 5)) := by
  dsimp [Expr.force]
  derive_result

-- if (0 == 0) then 7 else 9 → 7
-- The result 0 counts as success.
example : IsMultiReduction
    (ifThenElse (.app (.lam (Expr.delay (.int 7))) (.intOp .eq (.int 0) (.int 0))) (.int 9))
    (.int 7) := by
  dsimp [ifThenElse, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- if (0 == 1) then 7 else 9 → 9
-- If the condition produces no results, if evaluates the else branch.
example : IsMultiReduction
    (ifThenElse (.app (.lam (Expr.delay (.int 7))) (.intOp .eq (.int 0) (.int 1))) (.int 9))
    (.int 9) := by
  dsimp [ifThenElse, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- if (x = 1 | 2) then (x > 1) else 9 → fail
-- The condition first binds x = 1. The then branch fails, and if stops.
example : IsMultiReduction
    (ifThenElse (.app (.lam (Expr.delay (.intOp .gt (.var 0) (.int 1))))
      (.choice (.int 1) (.int 2))) (.int 9))
    .fail := by
  dsimp [ifThenElse, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- for (x = 1 | 2) do x → [1, 2]
-- The loop collects the two results into a tuple.
example : IsMultiReduction
    (forLoop (.app (.lam (Expr.delay (.var 0))) (.choice (.int 1) (.int 2))))
    (.cons (.int 1) (.cons (.int 2) .nil)) := by
  dsimp [forLoop, zFix, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- for (x = [1, 2]) do x → [[1, 2]]
-- A tuple is one result.
example : IsMultiReduction
    (forLoop (.app (.lam (Expr.delay (.var 0))) (.cons (.int 1) (.cons (.int 2) .nil))))
    (.cons (.cons (.int 1) (.cons (.int 2) .nil)) .nil) := by
  dsimp [forLoop, zFix, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- for (x = []) do x → [[]]
-- An empty tuple is still one result.
example : IsMultiReduction
    (forLoop (.app (.lam (Expr.delay (.var 0))) .nil)) (.cons .nil .nil) := by
  dsimp [forLoop, zFix, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- for (x = fail) do x → []
-- The generator produces no results, so the loop returns an empty tuple.
example : IsMultiReduction
    (forLoop (.app (.lam (Expr.delay (.var 0))) .fail)) .nil := by
  dsimp [forLoop, zFix, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

/-- Bind x to each successful result of (1 | 2 | 3) > 1, then delay returning x.
p = (λx. λu. x) ((1 | 2 | 3) > 1)
-/
def successfulValues : Expr :=
  .app (.lam (Expr.delay (.var 0)))
    (.intOp .gt (.choice (.int 1) (.choice (.int 2) (.int 3))) (.int 1))

-- if (x = (1 | 2 | 3) > 1) then x else 0 → 2
example : IsMultiReduction (ifThenElse successfulValues (.int 0)) (.int 2) := by
  dsimp [successfulValues, ifThenElse, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- for (x = (1 | 2 | 3) > 1) do x → [2, 3]
example : IsMultiReduction (forLoop successfulValues) (.cons (.int 2) (.cons (.int 3) .nil)) := by
  dsimp [successfulValues, forLoop, zFix, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- for (x = 1 | 2; x > 1) do x → [2]
-- A failing generator path is skipped.
example : IsMultiReduction
    (forLoop (.app (.lam (
      .app (.lam (Expr.delay (.var 1))) (.intOp .gt (.var 0) (.int 1))))
      (.choice (.int 1) (.int 2))))
    (.cons (.int 2) .nil) := by
  dsimp [forLoop, zFix, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- for (x = 1 | 2) do (x > 1) → fail
-- The same check in the body fails the loop.
example : IsMultiReduction
    (forLoop (.app (.lam (Expr.delay (.intOp .gt (.var 0) (.int 1))))
      (.choice (.int 1) (.int 2))))
    .fail := by
  dsimp [forLoop, zFix, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- for (x = 1 | 2) do (x | x + 10) → [1, 2] | [1, 12] | [11, 2] | [11, 12]
-- Each successful body contributes one position to each tuple combination.
example : IsMultiReduction
    (forLoop (.app (.lam (Expr.delay (
      .choice (.var 0) (.intOp .add (.var 0) (.int 10)))))
      (.choice (.int 1) (.int 2))))
    (.choice (.cons (.int 1) (.cons (.int 2) .nil))
      (.choice (.cons (.int 1) (.cons (.int 12) .nil))
        (.choice (.cons (.int 11) (.cons (.int 2) .nil))
          (.cons (.int 11) (.cons (.int 12) .nil))))) := by
  dsimp [forLoop, zFix, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

end Lot.Examples.Control
