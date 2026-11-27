module

public import Lot.Core.Reduction

@[expose] public section

namespace Lot

def OrdinaryCtx.stepAt (O : OrdinaryCtx) (a : Expr) (r : Option Config) (σ : Store) :
    Option Config :=
  match a with
  | .fail => some (.fail, σ)                                                  -- ordinaryFail
  | .choice (.val v) e => some (.choice (O.plug (.val v)) (O.plug e), σ)      -- ordinaryChoice
  | _ => r.map fun (a', σ') => (O.plug a', σ')                                -- context

def Expr.step : Expr → Store → Option Config
  | .app f a, σ =>
      match f with
      | .val v =>
        match a with
        | .val w =>
          match v with
          | .lam body => some (body.betaReduce (.val w), σ)                   -- beta
          | _ => none
        | _ => (OrdinaryCtx.appArg v).stepAt a (a.step σ) σ
      | _ => (OrdinaryCtx.appFun a).stepAt f (f.step σ) σ
  | .fix a, σ =>
      match a with
      | .val (.lam body) => some (body.betaReduce (.fix (.lam body)), σ)      -- fixUnfold
      | .val _ => none
      | _ => OrdinaryCtx.fixArg.stepAt a (a.step σ) σ
  | .intOp op a b, σ =>
      match a with
      | .val v =>
        match b with
        | .val w =>
          match v, w with
          | .int n₁, .int n₂ => some (op.eval n₁ n₂, σ)                       -- intOpEval
          | _, _ => none
        | _ => (OrdinaryCtx.intOpRight op v).stepAt b (b.step σ) σ
      | _ => (OrdinaryCtx.intOpLeft op b).stepAt a (a.step σ) σ
  | .index a i, σ =>
      match a with
      | .val v =>
        match i with
        | .val w =>
          match v, w with
          | .tuple _, .int (.negSucc _) => some (.fail, σ)                    -- indexNegative
          | .tuple .nil, .int (.ofNat _) => some (.fail, σ)                   -- indexEmpty
          | .tuple (.cons v _), .int (.ofNat 0) => some (.val v, σ)           -- indexZero
          | .tuple (.cons _ t), .int (.ofNat (n + 1)) =>                      -- indexSucc
              some (.index (.tuple t) (.int (Int.ofNat n)), σ)
          | _, _ => none
        | _ => (OrdinaryCtx.indexPos v).stepAt i (i.step σ) σ
      | _ => (OrdinaryCtx.indexTuple i).stepAt a (a.step σ) σ
  | .cons a b, σ =>
      match a with
      | .val v =>
        match b with
        | .val (.tuple t) => some (.tuple (.cons v t), σ)                     -- consTuple
        | .val _ => none
        | _ => (OrdinaryCtx.consTail v).stepAt b (b.step σ) σ
      | _ => (OrdinaryCtx.consHead b).stepAt a (a.step σ) σ
  | .tupleCase a f g, σ =>
      match a with
      | .val (.tuple .nil) => some (f.force, σ)                               -- tupleCaseEmpty
      | .val (.tuple (.cons v t)) =>                                          -- tupleCaseCons
          some (.app (.app g (.val v)) (.tuple t), σ)
      | .val _ => none
      | _ => (OrdinaryCtx.tupleCaseArg f g).stepAt a (a.step σ) σ
  | .ref a, σ =>
      match a with
      | .val v => some (.loc σ.length, σ ++ [v])                              -- alloc
      | _ => OrdinaryCtx.refArg.stepAt a (a.step σ) σ
  | .deref a, σ =>
      match a with
      | .val (.loc ℓ) => σ[ℓ]?.map fun v => (.val v, σ)                       -- deref
      | .val _ => none
      | _ => OrdinaryCtx.derefArg.stepAt a (a.step σ) σ
  | .assign a b, σ =>
      match a with
      | .val v =>
        match b with
        | .val w =>
          match v with
          | .loc ℓ => if ℓ < σ.length then some (.unit, σ.set ℓ w) else none  -- assign
          | _ => none
        | _ => (OrdinaryCtx.assignVal v).stepAt b (b.step σ) σ
      | _ => (OrdinaryCtx.assignLoc b).stepAt a (a.step σ) σ
  | .choice a b, σ =>
      match a with
      | .fail => some (b, σ)                                                  -- choiceFail
      | .choice (.val v) a' => some (.choice (.val v) (.choice a' b), σ)      -- choiceExpose
      | _ => (a.step σ).map fun (a', σ') => (.choiceSaved σ a' b, σ')         -- enterChoice
  | .split a f g, σ =>
      match a with
      | .fail => some (f.force, σ)                                            -- splitFail
      | .val v => some (.app (.app g (.val v)) Expr.fail.delay, σ)            -- splitValue
      | .choice (.val v) e => some (.app (.app g (.val v)) e.delay, σ)        -- splitChoice
      | _ => (a.step σ).map fun (a', σ') => (.splitSaved σ a' f g, σ')        -- enterSplit
  | .choiceSaved σ₀ a b, σ =>
      match a with
      | .val v => some (.choice (.val v) b, σ)                                -- choiceCommitValue
      | .choice (.val v) e => some (.choice (.choice (.val v) e) b, σ)        -- choiceCommitChoice
      | .fail => some (.choice .fail b, σ₀)                                   -- choiceRollback
      | _ => (a.step σ).map fun (a', σ') => (.choiceSaved σ₀ a' b, σ')        -- context
  | .splitSaved σ₀ a f g, σ =>
      match a with
      | .val v => some (.split (.val v) f g, σ)                               -- splitCommitValue
      | .choice (.val v) e => some (.split (.choice (.val v) e) f g, σ)       -- splitCommitChoice
      | .fail => some (.split .fail f g, σ₀)                                  -- splitRollback
      | _ => (a.step σ).map fun (a', σ') => (.splitSaved σ₀ a' f g, σ')       -- context
  | .val _, _ => none
  | .var _, _ => none
  | .fail, _ => none

end Lot
