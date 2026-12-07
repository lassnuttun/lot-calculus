import Lot.Examples.Recursion
import Lot.Metatheory.Inference

/-! Each example is checked by letting the kernel compute `infer`. -/

namespace Lot.Examples.Typing

/-! ## Programs that have a type -/

-- λx. x : α → α
theorem ex1 : Expr.HasType [] [] Expr.id (.arrow (.tvar 0) (.tvar 0)) none :=
  infer_sound (by decide +kernel)

/-- let r = ref 0 in r := 1; if (r := 2; 1 == 2) then 7 else !r -/
def rollback : Expr :=
  letIn (.ref (.int 0)) (
    seq (.assign (.var 0) (.int 1)) (
    ifThenElse [.expr (.assign (.var 0) (.int 2)), .expr (.intOp .eq (.int 1) (.int 2))]
      (.int 7)
      (.deref (.var 0))))

-- rollback : int
theorem ex2 : Expr.HasType [] [] rollback .int none :=
  infer_sound (by decide +kernel)

-- fact : int → int
theorem ex3 : Expr.HasType [] [] Recursion.fact (.arrow .int .int) none :=
  infer_sound (by decide +kernel)

/-- for (x = 1 | 2 | 3; y = 1 | 2 | 3; x < y) do [x, y] -/
def pairs : Expr :=
  forLoop [
      .bind (.choice (.int 1) (.choice (.int 2) (.int 3))),
      .bind (.choice (.int 1) (.choice (.int 2) (.int 3))),
      .expr (.intOp .lt (.var 1) (.var 0))]
    (.cons (.var 1) (.cons (.var 0) .nil))

-- pairs : [[int]]
theorem ex4 : Expr.HasType [] [] pairs (.list (.list .int)) none :=
  infer_sound (by decide +kernel)

-- split (1 | (2 + 3)) (λu. fail) (λx. λtail. tail ()) : int
theorem ex5 : Expr.HasType [] []
    (.split (.choice (.int 1) (.intOp .add (.int 2) (.int 3)))
      (.lam .fail) (.lam (.lam (Expr.force (.var 0)))))
    .int none :=
  infer_sound (by decide +kernel)

-- fail fail : τ for every type τ
-- fail can have any type, so it can be both the function and its argument.
theorem ex6 (τ : Ty) : Expr.HasType [] [] (.app .fail .fail) τ none :=
  hasType_iff_infer.mpr ⟨.tvar 2, by decide +kernel, fun _ => τ, rfl⟩

-- λx. if (x > 0) then x else fail : int → int
-- fail takes the type of the other branch.
theorem ex7 : Expr.HasType [] []
    (.lam (ifThenElse [.expr (.intOp .gt (.var 0) (.int 0))] (.var 0) .fail))
    (.arrow .int .int) none :=
  infer_sound (by decide +kernel)

/-! ## Programs that have no type -/

-- 1 + () has no type
-- It would get stuck: there is no rule for adding a unit.
theorem ex8 : ¬ ∃ τ, Expr.HasType [] [] (.intOp .add (.int 1) .unit) τ none :=
  infer_eq_none_iff.mp (by decide +kernel)

-- if (1 == 2) then 7 else () has no type
-- It evaluates to () without getting stuck, but its branches have different types.
theorem ex9 : ¬ ∃ τ, Expr.HasType [] []
    (ifThenElse [.expr (.intOp .eq (.int 1) (.int 2))] (.int 7) .unit) τ none :=
  infer_eq_none_iff.mp (by decide +kernel)

end Lot.Examples.Typing
