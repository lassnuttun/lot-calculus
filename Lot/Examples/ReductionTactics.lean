import Lot.Metatheory.Evaluation

namespace Lot.Examples.ReductionTactics

syntax "reduction_step" : tactic
macro_rules
  | `(tactic| reduction_step) => `(tactic| (apply Lot.Expr.step_eq_some_iff.mp; rfl))

syntax "derive_result" : tactic
macro_rules
  | `(tactic| derive_result) => `(tactic| solve |
    repeat
      first
      | exact Relation.ReflTransGen.refl
      | (refine Relation.ReflTransGen.head (by reduction_step) ?_
         try dsimp [Lot.Expr.betaReduce, Lot.Expr.subst, Lot.Expr.shift, shiftIndex, IntOp.eval]))

end Lot.Examples.ReductionTactics
