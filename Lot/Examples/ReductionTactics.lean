import Lot.Metatheory.Evaluation

namespace Lot.Examples.ReductionTactics

syntax "reduction_step" : tactic
macro_rules
  | `(tactic| reduction_step) => `(tactic| (apply Lot.Expr.step_eq_some_iff.mp; rfl))

syntax "derive_result" : tactic
macro_rules
  | `(tactic| derive_result) => `(tactic| (
    refine And.intro ?_ (by constructor)
    solve |
      repeat
        first
        | exact Relation.ReflTransGen.refl
        | (refine Relation.ReflTransGen.head (by reduction_step) ?_
           try dsimp [Lot.Expr.betaReduce, Lot.Expr.delay, Lot.Expr.force,
             Lot.Expr.subst, Lot.Value.subst, Lot.Tuple.subst,
             Lot.Expr.shift, Lot.Value.shift, Lot.Tuple.shift, Lot.shiftIndex,
             Lot.OrdinaryCtx.plug, Lot.IntOp.eval])))

end Lot.Examples.ReductionTactics
