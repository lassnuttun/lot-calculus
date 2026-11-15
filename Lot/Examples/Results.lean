import Lot.Examples.ReductionTactics

namespace Lot.Examples.Results

/-- Add ten to each result supplied by the argument.
addTen x = x + 10
-/
def addTen : Expr := .lam (.intOp .add (.var 0) (.int 10))

-- addTen fail → fail
-- There is no argument value with which to run the body.
example : IsMultiReduction (.app addTen .fail) .fail := by
  dsimp [addTen]
  derive_result

-- addTen 1 → 11
example : IsMultiReduction (.app addTen (.int 1)) (.int 11) := by
  dsimp [addTen]
  derive_result

-- addTen (1 | 2) → 11 | 12
-- Both argument results continue through the body.
example : IsMultiReduction
    (.app addTen (.choice (.int 1) (.int 2)))
    (.choice (.int 11) (.int 12)) := by
  dsimp [addTen]
  derive_result

-- addTen (2 | fail | 1 | 2) → 12 | 11 | 12
-- Failure contributes no result; successful results keep their order and duplicates.
example : IsMultiReduction
    (.app addTen (.choice (.int 2) (.choice .fail (.choice (.int 1) (.int 2)))))
    (.choice (.int 12) (.choice (.int 11) (.int 12))) := by
  dsimp [addTen]
  derive_result

-- (addTen | (λx. x * 2)) (1 | 2) → 11 | 12 | 2 | 4
-- Each function receives every argument result before the next function is used.
example : IsMultiReduction
    (.app (.choice addTen (.lam (.intOp .mul (.var 0) (.int 2))))
      (.choice (.int 1) (.int 2)))
    (.choice (.int 11) (.choice (.int 12) (.choice (.int 2) (.int 4)))) := by
  dsimp [addTen]
  derive_result

-- 3 < 5 → 3
-- A successful comparison returns its left operand.
example : IsMultiReduction (.intOp .lt (.int 3) (.int 5)) (.int 3) := by
  derive_result

-- 10 + (3 < 5) → 13
-- The returned operand participates in further computation.
example : IsMultiReduction
    (.intOp .add (.int 10) (.intOp .lt (.int 3) (.int 5))) (.int 13) := by
  derive_result

-- 10 + (5 < 3) → fail
-- A failed comparison supplies no operand for the addition.
example : IsMultiReduction
    (.intOp .add (.int 10) (.intOp .lt (.int 5) (.int 3))) .fail := by
  derive_result

-- (5 | 1 | 3) < 4 → 1 | 3
-- Comparisons filter the left-hand results.
example : IsMultiReduction
    (.intOp .lt (.choice (.int 5) (.choice (.int 1) (.int 3))) (.int 4))
    (.choice (.int 1) (.int 3)) := by
  derive_result

-- 3 < (2 | 4 | 5) → 3 | 3
-- Each successful comparison returns the same left operand.
example : IsMultiReduction
    (.intOp .lt (.int 3) (.choice (.int 2) (.choice (.int 4) (.int 5))))
    (.choice (.int 3) (.int 3)) := by
  derive_result

-- (λx. 7) fail → fail
-- Even an unused argument is evaluated.
example : IsMultiReduction (.app (.lam (.int 7)) .fail) .fail := by
  derive_result

-- fail + later → fail
-- Failure on the left prevents evaluation of the right operand.
example (later : Expr) : IsReduction (.intOp .add .fail later) .fail :=
  .context .hole (.context .hole (.intOpLeftFail .add later))

-- ((λx. x) 1) | ((λx. x) 2) → 1 | ((λx. x) 2)
-- First expose the left result, then continue with the right computation.
example : IsReduction
    (.choice (.app .id (.int 1)) (.app .id (.int 2)))
    (.choice (.int 1) (.app .id (.int 2))) := by
  reduction_step

example : IsReduction
    (.choice (.int 1) (.app .id (.int 2)))
    (.choice (.int 1) (.int 2)) := by
  reduction_step

-- [1 | 2, 1 | 2] → [1, 1] | [1, 2] | [2, 1] | [2, 2]
-- Each tuple position makes its own choice.
example : IsMultiReduction
    (.cons (.choice (.int 1) (.int 2)) (.cons (.choice (.int 1) (.int 2)) .nil))
    (.choice (.cons (.int 1) (.cons (.int 1) .nil))
      (.choice (.cons (.int 1) (.cons (.int 2) .nil))
        (.choice (.cons (.int 2) (.cons (.int 1) .nil))
          (.cons (.int 2) (.cons (.int 2) .nil))))) := by
  derive_result

-- (λx. [x, x]) (1 | 2) → [1, 1] | [2, 2]
-- Binding selects a value once, and both uses of x share it.
example : IsMultiReduction
    (.app (.lam (.cons (.var 0) (.cons (.var 0) .nil))) (.choice (.int 1) (.int 2)))
    (.choice (.cons (.int 1) (.cons (.int 1) .nil))
      (.cons (.int 2) (.cons (.int 2) .nil))) := by
  derive_result

-- (λx. (λf. (λx. f x) (1 | 2)) (λy. x + y)) 10 → 11 | 12
-- The function f retains the outer x = 10; the inner x supplies 1 or 2 as its argument.
example : IsMultiReduction
    (.app (.lam (
      .app (.lam (
        .app (.lam (.app (.var 1) (.var 0))) (.choice (.int 1) (.int 2))))
        (.lam (.intOp .add (.var 1) (.var 0)))))
      (.int 10))
    (.choice (.int 11) (.int 12)) := by
  derive_result

-- [1, fail | 2] → [1, 2]
-- A successful alternative supplies the second element.
example : IsMultiReduction
    (.cons (.int 1) (.cons (.choice .fail (.int 2)) .nil))
    (.cons (.int 1) (.cons (.int 2) .nil)) := by
  derive_result

-- [1, fail] → fail
-- Every element must produce a value.
example : IsMultiReduction (.cons (.int 1) (.cons .fail .nil)) .fail := by
  derive_result

-- [1, fail][0] → fail
-- Indexing waits for the whole tuple, including its tail.
example : IsMultiReduction
    (.index (.cons (.int 1) (.cons .fail .nil)) (.int 0)) .fail := by
  derive_result

/-- A tuple containing an empty tuple and a two-element tuple.
boxes = [[], [1, 2]]
-/
def boxes : Expr := .cons .nil (.cons (.cons (.int 1) (.cons (.int 2) .nil)) .nil)

-- boxes[0] → []
-- Retrieving an empty tuple succeeds.
example : IsMultiReduction (.index boxes (.int 0)) .nil := by
  dsimp [boxes]
  derive_result

-- boxes[1] → [1, 2]
-- Indexing preserves the selected tuple as a single result.
example : IsMultiReduction (.index boxes (.int 1)) (.cons (.int 1) (.cons (.int 2) .nil)) := by
  dsimp [boxes]
  derive_result

-- boxes[2] → fail
-- An absent position produces no result.
example : IsMultiReduction (.index boxes (.int 2)) .fail := by
  dsimp [boxes]
  derive_result

-- boxes[2 | -1 | (2 - 1)] → [1, 2]
-- Position expressions can branch and compute; failed positions are discarded.
example : IsMultiReduction
    (.index boxes (.choice (.int 2) (.choice (.int (-1))
      (.intOp .sub (.int 2) (.int 1)))))
    (.cons (.int 1) (.cons (.int 2) .nil)) := by
  dsimp [boxes]
  derive_result

-- ([7] | [8, 9])[0] → 7 | 8
-- Indexing applies to each tuple result.
example : IsMultiReduction
    (.index (.choice (.cons (.int 7) .nil) (.cons (.int 8) (.cons (.int 9) .nil)))
      (.int 0))
    (.choice (.int 7) (.int 8)) := by
  derive_result

/-- Return the first element of a nonempty tuple, or zero for an empty tuple.
frontOrZero xs = match xs with [] → 0 | head :: tail → head
-/
def frontOrZero : Expr :=
  .lam (.tupleCase (.var 0) (.lam (.int 0)) (.lam (.lam (.var 1))))

-- frontOrZero ([] | [7, 8]) → 0 | 7
-- Each tuple selects its own handler.
example : IsMultiReduction
    (.app frontOrZero (.choice .nil (.cons (.int 7) (.cons (.int 8) .nil))))
    (.choice (.int 0) (.int 7)) := by
  dsimp [frontOrZero]
  derive_result

-- (match fail with [] → 0 | head :: tail → head) → fail
-- A failed scrutinee invokes neither handler, including the empty-tuple handler.
example : IsMultiReduction
    (.tupleCase .fail (.lam (.int 0)) (.lam (.lam (.var 1)))) .fail := by
  derive_result

end Lot.Examples.Results
