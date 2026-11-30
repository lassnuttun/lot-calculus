import Lot.Library.Derived
import Lot.Examples.ReductionTactics

namespace Lot.Examples.Results

/-- Add ten to each result supplied by the argument.
addTen x = x + 10
-/
def addTen : Expr := .lam (.intOp .add (.var 0) (.int 10))

-- addTen fail → fail
-- There is no argument value with which to run the body.
example : Evaluates
    (.app addTen .fail, [])
    (.fail, []) := by
  dsimp [addTen]
  derive_result

-- addTen 1 → 11
example : Evaluates
    (.app addTen (.int 1), [])
    (.int 11, []) := by
  dsimp [addTen]
  derive_result

-- addTen (1 | 2) → 11 | addTen 2
-- The choice passes through the application. Evaluation stops at the first value.
example : Evaluates
    (.app addTen (.choice (.int 1) (.int 2)), [])
    (.choice (.int 11) (.app addTen (.int 2)), []) := by
  dsimp [addTen]
  derive_result

-- all (addTen (1 | 2)) → [11, 12]
-- Both argument results continue through the body.
example : Evaluates
    (all (.app addTen (.choice (.int 1) (.int 2))), [])
    (.tuple (.cons (.int 11) (.cons (.int 12) .nil)), []) := by
  dsimp [addTen, all, forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- all (addTen (2 | fail | 1 | 2)) → [12, 11, 12]
-- Failure contributes no result; successful results keep their order and duplicates.
example : Evaluates
    (all (.app addTen (.choice (.int 2) (.choice .fail (.choice (.int 1) (.int 2))))), [])
    (.tuple (.cons (.int 12) (.cons (.int 11) (.cons (.int 12) .nil))), []) := by
  dsimp [addTen, all, forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- all ((addTen | (λx. x * 2)) (1 | 2)) → [11, 12, 2, 4]
-- Each function receives every argument result before the next function is used.
example : Evaluates
    (all (.app (.choice addTen (.lam (.intOp .mul (.var 0) (.int 2))))
      (.choice (.int 1) (.int 2))), [])
    (.tuple (.cons (.int 11) (.cons (.int 12) (.cons (.int 2) (.cons (.int 4) .nil)))), []) := by
  dsimp [addTen, all, forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- 3 < 5 → 3
-- A successful comparison returns its left operand.
example : Evaluates
    (.intOp .lt (.int 3) (.int 5), [])
    (.int 3, []) := by
  derive_result

-- 10 + (3 < 5) → 13
-- The returned operand participates in further computation.
example : Evaluates
    (.intOp .add (.int 10) (.intOp .lt (.int 3) (.int 5)), [])
    (.int 13, []) := by
  derive_result

-- 10 + (5 < 3) → fail
-- A failed comparison supplies no operand for the addition.
example : Evaluates
    (.intOp .add (.int 10) (.intOp .lt (.int 5) (.int 3)), [])
    (.fail, []) := by
  derive_result

-- all ((5 | 1 | 3) < 4) → [1, 3]
-- Comparisons filter the left-hand results.
example : Evaluates
    (all (.intOp .lt (.choice (.int 5) (.choice (.int 1) (.int 3))) (.int 4)), [])
    (.tuple (.cons (.int 1) (.cons (.int 3) .nil)), []) := by
  dsimp [all, forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- all (3 < (2 | 4 | 5)) → [3, 3]
-- Each successful comparison returns the same left operand.
example : Evaluates
    (all (.intOp .lt (.int 3) (.choice (.int 2) (.choice (.int 4) (.int 5)))), [])
    (.tuple (.cons (.int 3) (.cons (.int 3) .nil)), []) := by
  dsimp [all, forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- (λx. 7) fail → fail
-- Even an unused argument is evaluated.
example : Evaluates
    (.app (.lam (.int 7)) .fail, [])
    (.fail, []) := by
  derive_result

-- all ([1 | 2, 1 | 2]) → [[1, 1], [1, 2], [2, 1], [2, 2]]
-- Each tuple position makes its own choice.
example : Evaluates
    (all (.cons (.choice (.int 1) (.int 2)) (.cons (.choice (.int 1) (.int 2)) .nil)), [])
    (.tuple (.cons (.tuple (.cons (.int 1) (.cons (.int 1) .nil)))
      (.cons (.tuple (.cons (.int 1) (.cons (.int 2) .nil)))
        (.cons (.tuple (.cons (.int 2) (.cons (.int 1) .nil)))
          (.cons (.tuple (.cons (.int 2) (.cons (.int 2) .nil))) .nil)))), []) := by
  dsimp [all, forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- all ((λx. [x, x]) (1 | 2)) → [[1, 1], [2, 2]]
-- Binding selects a value once, and both uses of x share it.
example : Evaluates
    (all (.app (.lam (.cons (.var 0) (.cons (.var 0) .nil))) (.choice (.int 1) (.int 2))), [])
    (.tuple (.cons (.tuple (.cons (.int 1) (.cons (.int 1) .nil)))
      (.cons (.tuple (.cons (.int 2) (.cons (.int 2) .nil))) .nil)), []) := by
  dsimp [all, forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- all ((λx. (λf. (λx. f x) (1 | 2)) (λy. x + y)) 10) → [11, 12]
-- The function f retains the outer x = 10; the inner x supplies 1 or 2 as its argument.
example : Evaluates
    (all (.app (.lam (
      .app (.lam (
        .app (.lam (.app (.var 1) (.var 0))) (.choice (.int 1) (.int 2))))
        (.lam (.intOp .add (.var 1) (.var 0)))))
      (.int 10)), [])
    (.tuple (.cons (.int 11) (.cons (.int 12) .nil)), []) := by
  dsimp [all, forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- [1, fail | 2] → [1, 2]
-- A successful alternative supplies the second element.
example : Evaluates
    (.cons (.int 1) (.cons (.choice .fail (.int 2)) .nil), [])
    (.tuple (.cons (.int 1) (.cons (.int 2) .nil)), []) := by
  derive_result

-- [1, fail] → fail
-- Every element must produce a value.
example : Evaluates
    (.cons (.int 1) (.cons .fail .nil), [])
    (.fail, []) := by
  derive_result

-- [1, fail][0] → fail
-- Indexing waits for the whole tuple, including its tail.
example : Evaluates
    (.index (.cons (.int 1) (.cons .fail .nil)) (.int 0), [])
    (.fail, []) := by
  derive_result

/-- A tuple containing an empty tuple and a two-element tuple.
boxes = [[], [1, 2]]
-/
def boxes : Expr := .cons .nil (.cons (.cons (.int 1) (.cons (.int 2) .nil)) .nil)

-- boxes[0] → []
-- Retrieving an empty tuple succeeds.
example : Evaluates
    (.index boxes (.int 0), [])
    (.nil, []) := by
  dsimp [boxes]
  derive_result

-- boxes[1] → [1, 2]
-- Indexing preserves the selected tuple as a single result.
example : Evaluates
    (.index boxes (.int 1), [])
    (.tuple (.cons (.int 1) (.cons (.int 2) .nil)), []) := by
  dsimp [boxes]
  derive_result

-- boxes[2] → fail
-- An absent position produces no result.
example : Evaluates
    (.index boxes (.int 2), [])
    (.fail, []) := by
  dsimp [boxes]
  derive_result

-- boxes[2 | -1 | (2 - 1)] → [1, 2]
-- Position expressions can branch and compute; failed positions are discarded.
example : Evaluates
    (.index boxes (.choice (.int 2) (.choice (.int (-1))
      (.intOp .sub (.int 2) (.int 1)))), [])
    (.tuple (.cons (.int 1) (.cons (.int 2) .nil)), []) := by
  dsimp [boxes]
  derive_result

-- all (([7] | [8, 9])[0]) → [7, 8]
-- Indexing applies to each tuple result.
example : Evaluates
    (all (.index (.choice (.cons (.int 7) .nil) (.cons (.int 8) (.cons (.int 9) .nil)))
      (.int 0)), [])
    (.tuple (.cons (.int 7) (.cons (.int 8) .nil)), []) := by
  dsimp [all, forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

/-- Return the first element of a nonempty tuple, or zero for an empty tuple.
frontOrZero xs = match xs with [] → 0 | head :: tail → head
-/
def frontOrZero : Expr :=
  .lam (.tupleCase (.var 0) (.lam (.int 0)) (.lam (.lam (.var 1))))

-- all (frontOrZero ([] | [7, 8])) → [0, 7]
-- Each tuple selects its own handler.
example : Evaluates
    (all (.app frontOrZero (.choice .nil (.cons (.int 7) (.cons (.int 8) .nil)))), [])
    (.tuple (.cons (.int 0) (.cons (.int 7) .nil)), []) := by
  dsimp [frontOrZero, all, forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift,
    shiftIndex]
  derive_result

-- (match fail with [] → 0 | head :: tail → head) → fail
-- A failed scrutinee invokes neither handler, including the empty-tuple handler.
example : Evaluates
    (.tupleCase .fail (.lam (.int 0)) (.lam (.lam (.var 1))), [])
    (.fail, []) := by
  derive_result

end Lot.Examples.Results
