module

public import Lot.Core.Reduction

@[expose] public section

namespace Lot

/-- What becomes of an expression in an `O`. -/
inductive Outcome where
  | stuck
  | fail                      -- O[fail], O ≠ [·]
  | choice (e₁ e₂ : Expr)     -- O[e₁ | e₂], O ≠ [·]
  | step (c : Config)

/-- One more operation `o` waits for the operand `a`, whose own outcome is `r`. -/
def Outcome.wait (o : Expr → Expr) (a : Expr) (r : Outcome) : Outcome :=
  match a with
  | .fail => .fail
  | .choice e₁ e₂ => .choice (o e₁) (o e₂)
  | .choiceSaved _ _ _ => .stuck
  | _ =>
    match r with
    | .stuck => .stuck
    | .fail => .fail
    | .choice e₁ e₂ => .choice (o e₁) (o e₂)
    | .step (e', σ') => .step (o e', σ')

def Outcome.toConfig (σ : Store) : Outcome → Option Config
  | .stuck => none
  | .fail => some (.fail, σ)                                                  -- ordinaryFail
  | .choice e₁ e₂ => some (.choice e₁ e₂, σ)                                  -- ordinaryChoice
  | .step c => some c                                                         -- ordinary

/-- The operand of a `split` or the left operand of a `|`, with outcome `r`, takes a step. -/
def Outcome.operand (σ : Store) (b : Expr → Expr) (r : Outcome) : Outcome :=
  match r.toConfig σ with
  | some (a', σ') => .step (b a', σ')
  | none => .stuck

def Expr.outcome : Expr → Store → Outcome
  | .app f a, σ =>
      match f with
      | .val v =>
        match a with
        | .val w =>
          match v with
          | .lam body => .step (body.betaReduce (.val w), σ)                  -- beta
          | _ => .stuck
        | _ => (a.outcome σ).wait (.app (.val v) ·) a
      | _ => (f.outcome σ).wait (.app · a) f
  | .fix a, σ =>
      match a with
      | .val (.lam body) => .step (body.betaReduce (.fix (.lam body)), σ)     -- fixUnfold
      | .val _ => .stuck
      | _ => (a.outcome σ).wait .fix a
  | .intOp op a b, σ =>
      match a with
      | .val v =>
        match b with
        | .val w =>
          match v, w with
          | .int n₁, .int n₂ => .step (op.eval n₁ n₂, σ)                      -- intOpEval
          | _, _ => .stuck
        | _ => (b.outcome σ).wait (.intOp op (.val v) ·) b
      | _ => (a.outcome σ).wait (.intOp op · b) a
  | .index a i, σ =>
      match a with
      | .val v =>
        match i with
        | .val w =>
          match v, w with
          | .tuple t, .int n => .step (t.get n, σ)                            -- indexEval
          | _, _ => .stuck
        | _ => (i.outcome σ).wait (.index (.val v) ·) i
      | _ => (a.outcome σ).wait (.index · i) a
  | .cons a b, σ =>
      match a with
      | .val v =>
        match b with
        | .val (.tuple t) => .step (.tuple (.cons v t), σ)                    -- consTuple
        | .val _ => .stuck
        | _ => (b.outcome σ).wait (.cons (.val v) ·) b
      | _ => (a.outcome σ).wait (.cons · b) a
  | .ref a, σ =>
      match a with
      | .val v => .step (.loc σ.length, σ ++ [v])                             -- alloc
      | _ => (a.outcome σ).wait .ref a
  | .deref a, σ =>
      match a with
      | .val (.loc ℓ) =>
        match σ[ℓ]? with
        | some v => .step (.val v, σ)                                         -- deref
        | none => .stuck
      | .val _ => .stuck
      | _ => (a.outcome σ).wait .deref a
  | .assign a b, σ =>
      match a with
      | .val v =>
        match b with
        | .val w =>
          match v with
          | .loc ℓ => if ℓ < σ.length then .step (.unit, σ.set ℓ w) else .stuck  -- assign
          | _ => .stuck
        | _ => (b.outcome σ).wait (.assign (.val v) ·) b
      | _ => (a.outcome σ).wait (.assign · b) a
  | .split a f g, σ =>
      match a with
      | .fail => .step (f.force, σ)                                           -- splitFail
      | .val v => .step (.app (.app g (.val v)) Expr.fail.delay, σ)           -- splitValue
      | .choice (.val v) e => .step (.app (.app g (.val v)) e.delay, σ)       -- splitChoice
      | _ => (a.outcome σ).operand σ (.splitSaved σ · f g)                    -- enterSplit
  | .splitSaved σ₀ a f g, σ =>
      match a with
      | .val v => .step (.split (.val v) f g, σ)                              -- splitCommitValue
      | .choice (.val v) e => .step (.split (.choice (.val v) e) f g, σ)      -- splitCommitChoice
      | .fail => .step (.split .fail f g, σ₀)                                 -- splitRollback
      | _ => (a.outcome σ).operand σ (.splitSaved σ₀ · f g)                   -- insideSplit
  | .choice a b, σ =>
      match a with
      | .fail => .step (b, σ)                                                 -- choiceFail
      | .choice (.val v) a' => .step (.choice (.val v) (.choice a' b), σ)     -- choiceExpose
      | _ => (a.outcome σ).operand σ (.choiceSaved σ · b)                     -- enterChoice
  | .choiceSaved σ₀ a b, σ =>
      match a with
      | .val v => .step (.choice (.val v) b, σ)                               -- choiceCommitValue
      | .choice (.val v) e => .step (.choice (.choice (.val v) e) b, σ)       -- choiceCommitChoice
      | .fail => .step (.choice .fail b, σ₀)                                  -- choiceRollback
      | _ => (a.outcome σ).operand σ (.choiceSaved σ₀ · b)                    -- insideChoice
  | .val _, _ => .stuck
  | .var _, _ => .stuck
  | .fail, _ => .stuck

def Expr.step (e : Expr) (σ : Store) : Option Config :=
  (e.outcome σ).toConfig σ

end Lot
