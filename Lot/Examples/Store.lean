import Lot.Library.Derived
import Lot.Examples.ReductionTactics

namespace Lot.Examples.Store

-- let r = ref 0 in r := 1; if (r := 2; 1 == 2) then 7 else !r → 1, with r = 1
-- A failed condition undoes its own writes, but not the ones made before the if.
theorem ex1 : Evaluates
    (letIn (.ref (.int 0)) (
      seq (.assign (.var 0) (.int 1)) (
      ifThenElse [.expr (.assign (.var 0) (.int 2)), .expr (.intOp .eq (.int 1) (.int 2))]
        (.int 7)
        (.deref (.var 0)))), [])
    (.int 1, [.int 1]) := by
  dsimp [ifThenElse, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- let r = ref 0 in if (r := 1; 1 == 1) then !r else 7 → 1, with r = 1
-- The writes of a successful condition are kept.
theorem ex2 : Evaluates
    (letIn (.ref (.int 0)) (
      ifThenElse [.expr (.assign (.var 0) (.int 1)), .expr (.intOp .eq (.int 1) (.int 1))]
        (.deref (.var 0))
        (.int 7)), [])
    (.int 1, [.int 1]) := by
  dsimp [ifThenElse, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- let r = ref 0 in
--   for (x = 1 | 2 | 3 | 2; r := !r + 10; x ≠ 2) do (r := !r + x; !r) → [11, 24], with r = 24
-- The writes for x = 1 are visible to x = 3. The writes for x = 2 are undone both times.
theorem ex3 : Evaluates
    (letIn (.ref (.int 0)) (
      forLoop [
          .bind (.choice (.int 1) (.choice (.int 2) (.choice (.int 3) (.int 2)))),
          .expr (.assign (.var 1) (.intOp .add (.deref (.var 1)) (.int 10))),
          .expr (.intOp .ne (.var 0) (.int 2))]
        (seq (.assign (.var 1) (.intOp .add (.deref (.var 1)) (.var 0)))
          (.deref (.var 1)))), [])
    (.tuple (.cons (.int 11) (.cons (.int 24) .nil)), [.int 24]) := by
  dsimp [forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- let r = ref 0 in for (x = (r := 1; 1) | 2; x == 2) do !r → [0], with r = 0
-- The write made while producing x = 1 is undone too when a later clause fails.
theorem ex4 : Evaluates
    (letIn (.ref (.int 0)) (
      forLoop [
          .bind (.choice (seq (.assign (.var 0) (.int 1)) (.int 1)) (.int 2)),
          .expr (.intOp .eq (.var 0) (.int 2))]
        (.deref (.var 1))), [])
    (.tuple (.cons (.int 0) .nil), [.int 0]) := by
  dsimp [forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

-- (ref 1; fail) | ref 2 → ℓ₀, with the store [2]
-- The location allocated by the failed alternative is reclaimed and allocated again.
theorem ex5 : Evaluates
    (.choice (seq (.ref (.int 1)) .fail) (.ref (.int 2)), [])
    (.loc 0, [.int 2]) := by
  dsimp [seq, Expr.shift]
  derive_result

-- let r = ref 0 in
--   (r := 1; (if (r := 2; 1 == 1) then r := 3 else ()); fail) | !r → 0, with r = 0
-- The if keeps its writes, but the failure after it undoes them together with r := 1.
theorem ex6 : Evaluates
    (letIn (.ref (.int 0)) (
      .choice
        (seq (.assign (.var 0) (.int 1)) (
        seq
          (ifThenElse [.expr (.assign (.var 0) (.int 2)), .expr (.intOp .eq (.int 1) (.int 1))]
            (.assign (.var 0) (.int 3))
            .unit)
        .fail))
        (.deref (.var 0))), [])
    (.int 0, [.int 0]) := by
  dsimp [ifThenElse, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

/-- A computation that adds each of two values to r.
addBoth = let r = ref 0 in let x = 1 | 2 in r := !r + x; !r
-/
def addBoth : Expr :=
  letIn (.ref (.int 0)) (
    letIn (.choice (.int 1) (.int 2)) (
      seq (.assign (.var 1) (.intOp .add (.deref (.var 1)) (.var 0)))
        (.deref (.var 1))))

-- one addBoth → 1, with r = 1
-- The addition of 2 is not run.
theorem ex7 : Evaluates (one addBoth, []) (.int 1, [.int 1]) := by
  dsimp [addBoth, one, ifThenElse, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift,
    shiftIndex]
  derive_result

-- all addBoth → [1, 3], with r = 3
-- The addition of 2 sees the addition of 1.
theorem ex8 : Evaluates
    (all addBoth, [])
    (.tuple (.cons (.int 1) (.cons (.int 3) .nil)), [.int 3]) := by
  dsimp [addBoth, all, forLoop, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift, shiftIndex]
  derive_result

/-- A computation that writes and then fails.
writeAndFail = let r = ref 0 in r := 1; fail
-/
def writeAndFail : Expr :=
  letIn (.ref (.int 0)) (seq (.assign (.var 0) (.int 1)) .fail)

-- writeAndFail → fail, with r = 1
-- A failure by itself does not undo anything.
theorem ex9 : Evaluates (writeAndFail, []) (.fail, [.int 1]) := by
  dsimp [writeAndFail, letIn, seq, Expr.shift]
  derive_result

-- one writeAndFail → fail, with the empty store
-- A failed program leaves the store as it was.
theorem ex10 : Evaluates (one writeAndFail, []) (.fail, []) := by
  dsimp [writeAndFail, one, ifThenElse, scope, letIn, seq, Expr.delay, Expr.force, Expr.shift,
    shiftIndex]
  derive_result

-- ((ℓ₀ := 1; 1) | 2) = 2 → 2, from and to the store [0]
-- The comparison outside the choice makes the first alternative fail, and its write is undone.
theorem ex11 : Evaluates
    (.intOp .eq (.choice (seq (.assign (.loc 0) (.int 1)) (.int 1)) (.int 2)) (.int 2), [.int 0])
    (.int 2, [.int 0]) := by
  dsimp [seq, Expr.shift]
  derive_result

end Lot.Examples.Store
