module

public import Lot.Core.DeBruijn
public import Lot.Library.Recursion

@[expose] public section

namespace Lot

/-- Run the then branch when the condition first succeeds; otherwise run the else branch.
Failure in the then branch does not select the else branch.

In named lambda notation:
p ≔ (λx₁ … xₙ. (λu. λv. thenBody) condition) e₁ … eₙ
e ≔ elseBody

The condition and thenBody share the bindings x₁ … xₙ.
Each success produces a then thunk; ifThenElse calls the first one.
-/
def ifThenElse (p e : Expr) : Expr :=
  .split p (Expr.delay e) (.lam (.lam (Expr.force (.var 1))))

/-- Run the body for each successful generator path and combine its results into tuples.
Failed generator paths are skipped. A failing body makes the whole loop fail.

In named lambda notation:
p ≔ (λx₁ … xₙ. (λu. λv. body) condition) e₁ … eₙ

The condition and body share the bindings x₁ … xₙ.
Each success produces a body thunk; forLoop calls it before resuming the generator.
-/
def forLoop (p : Expr) : Expr :=
  let f : Expr := .lam .nil
  let g : Expr :=
    .app zFix (
      .lam (
        .lam (
          .lam (
            .cons (Expr.force (.var 1)) (
              .split (Expr.force (.var 0)) f (.var 2))))))
  .split p f g

end Lot
