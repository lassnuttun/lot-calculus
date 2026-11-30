module

public import Lot.Core.DeBruijn

@[expose] public section

namespace Lot

/-- Evaluate e₂ with a variable bound to the value of e₁.

In named lambda notation:
let x = e₁ in e₂ ≔ (λx. e₂) e₁
-/
def letIn (e₁ e₂ : Expr) : Expr := .app (.lam e₂) e₁

/-- Evaluate e₁, discard its value, and continue with e₂.

In named lambda notation:
e₁; e₂ ≔ (λu. e₂) e₁
-/
def seq (e₁ e₂ : Expr) : Expr := .app (.lam (e₂.shift 1 0)) e₁

/-- A clause in the head of an if or a for. A variable bound by a clause is in scope in the
clauses after it and in the then branch or the loop body. -/
inductive Clause where
  | bind (e : Expr)  -- x = e
  | expr (e : Expr)  -- e

/-- Put an expression in the scope of a list of clauses.

In named lambda notation:
scope () e           ≔ e
scope (x = e₁; cs) e ≔ let x = e₁ in scope cs e
scope (e₁; cs) e     ≔ e₁; scope cs e
-/
def scope : List Clause → Expr → Expr
  | [], e => e
  | .bind e₁ :: cs, e => letIn e₁ (scope cs e)
  | .expr e₁ :: cs, e => seq e₁ (scope cs e)

/-- Run the then branch with the first values of the variables that make every clause succeed.
If there are none, run the else branch. If the then branch fails, the whole if fails.

In named lambda notation:
if (cs) then e₁ else e₂ ≔ split (scope cs (λu. e₁)) (λu. e₂) (λt. λtail. t ())
-/
def ifThenElse (cs : List Clause) (e₁ e₂ : Expr) : Expr :=
  .split (scope cs e₁.delay) e₂.delay (.lam (.lam (Expr.force (.var 1))))

/-- Run the body with all values of the variables that make every clause succeed, in order, and
collect the values of the body into a tuple. If the body fails, the whole loop fails.

In named lambda notation:
for (cs) do e ≔ split (scope cs (λu. e)) f g
f ≔ λu. []
g ≔ fix (λg. λt. λtail. t () :: split (tail ()) f g)
-/
def forLoop (cs : List Clause) (e : Expr) : Expr :=
  let f : Expr := .lam .nil
  let g : Expr :=
    .fix (
      .lam (
        .lam (
          .lam (
            .cons (Expr.force (.var 1)) (
              .split (Expr.force (.var 0)) f (.var 2))))))
  .split (scope cs e.delay) f g

/-- Take the first value of an expression and discard the remaining computation.

In named lambda notation:
one e ≔ if (x = e) then x else fail

As in Verse, a program is one e: the whole expression runs inside the condition, so when it
fails, all its writes are rolled back.
-/
def one (e : Expr) : Expr := ifThenElse [.bind e] (.var 0) .fail

/-- Collect all values of an expression into a tuple.

In named lambda notation:
all e ≔ for (x = e) do x
-/
def all (e : Expr) : Expr := forLoop [.bind e] (.var 0)

end Lot
