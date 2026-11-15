import Lot.Metatheory.Congruence

namespace Lot.Examples.ReductionTactics

open Lean Meta Elab Tactic

-- These tactics construct kernel-checked derivations using the core rules.
private partial def proveCompleted (goal : MVarId) : MetaM Unit := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let some value := target.getAppArgs[0]? | throwError "Expected a completion goal"
  let value ← whnf value
  let rule ← match target.getAppFn.constName?.getD .anonymous,
      value.getAppFn.constName?.getD .anonymous with
    | ``IsSingle, ``Lot.Expr.unit => pure ``IsSingle.unit
    | ``IsSingle, ``Lot.Expr.int => pure ``IsSingle.int
    | ``IsSingle, ``Lot.Expr.lam => pure ``IsSingle.lam
    | ``IsSingle, ``Lot.Expr.nil | ``IsSingle, ``Lot.Expr.cons => pure ``IsSingle.tuple
    | ``IsTupleValue, ``Lot.Expr.nil => pure ``IsTupleValue.nil
    | ``IsTupleValue, ``Lot.Expr.cons => pure ``IsTupleValue.cons
    | _, _ => throwError "Cannot prove completion of {value}"
  for subgoal in ← goal.apply (mkConst rule) do
    proveCompleted subgoal

syntax "completed" : tactic
elab_rules : tactic
  | `(tactic| completed) => liftMetaTactic fun goal => do
    proveCompleted goal
    return []

private def sourceConstructor : TacticM Name := do
  let target ← getMainTarget
  let some source := target.getAppArgs[0]? | throwError "Expected a reduction goal"
  let source ← whnf (← instantiateMVars source)
  return source.getAppFn.constName?.getD .anonymous

syntax "local_step" : tactic
elab_rules : tactic
  | `(tactic| local_step) => withMainContext do
    match ← sourceConstructor with
    | ``Lot.Expr.choice => evalTactic (← `(tactic| first
      | (apply IsLocalReduction.choiceFail)
      | (refine IsLocalReduction.choiceExpose ⟨_, ?_⟩ _ _; completed)))
    | ``Lot.Expr.app => evalTactic (← `(tactic| first
      | (apply IsLocalReduction.appFail)
      | (refine IsLocalReduction.appFunctions ⟨_, ?_⟩ _ _; completed)
      | (refine IsLocalReduction.argFail ⟨_, ?_⟩; completed)
      | (refine IsLocalReduction.appArguments ⟨_, ?_⟩ ⟨_, ?_⟩ _ <;> completed)
      | (refine IsLocalReduction.beta _ ⟨_, ?_⟩; completed)))
    | ``Lot.Expr.intOp => evalTactic (← `(tactic| first
      | (apply IsLocalReduction.intOpLeftFail)
      | (refine IsLocalReduction.intOpLeftChoices _ ⟨_, ?_⟩ _ _; completed)
      | (refine IsLocalReduction.intOpRightFail _ ⟨_, ?_⟩; completed)
      | (refine IsLocalReduction.intOpRightChoices _ ⟨_, ?_⟩ ⟨_, ?_⟩ _ <;> completed)
      | (apply IsLocalReduction.intOpEval)))
    | ``Lot.Expr.index => evalTactic (← `(tactic| first
      | (apply IsLocalReduction.indexTupleFail)
      | (refine IsLocalReduction.indexTupleChoices ⟨_, ?_⟩ _ _; completed)
      | (refine IsLocalReduction.indexPositionFail ⟨_, ?_⟩; completed)
      | (refine IsLocalReduction.indexPositionChoices ⟨_, ?_⟩ ⟨_, ?_⟩ _ <;> completed)
      | (refine IsLocalReduction.indexNegative ⟨_, ?_⟩ _; completed)
      | (apply IsLocalReduction.indexEmpty)
      | (refine IsLocalReduction.indexZero ⟨_, ?_⟩ ⟨_, ?_⟩ <;> completed)
      | (refine IsLocalReduction.indexSucc ⟨_, ?_⟩ ⟨_, ?_⟩ _ <;> completed)))
    | ``Lot.Expr.split => evalTactic (← `(tactic| first
      | (apply IsLocalReduction.splitFail)
      | (refine IsLocalReduction.splitSingle ⟨_, ?_⟩ _ _; completed)
      | (refine IsLocalReduction.splitChoice ⟨_, ?_⟩ _ _ _; completed)))
    | ``Lot.Expr.cons => evalTactic (← `(tactic| first
      | (apply IsLocalReduction.consFail)
      | (refine IsLocalReduction.consHeads ⟨_, ?_⟩ _ _; completed)
      | (refine IsLocalReduction.consTailFail ⟨_, ?_⟩; completed)
      | (refine IsLocalReduction.consTails ⟨_, ?_⟩ ⟨_, ?_⟩ _ <;> completed)))
    | ``Lot.Expr.tupleCase => evalTactic (← `(tactic| first
      | (apply IsLocalReduction.tupleCaseFail)
      | (refine IsLocalReduction.tupleCaseChoices ⟨_, ?_⟩ _ _ _; completed)
      | (apply IsLocalReduction.tupleCaseEmpty)
      | (refine IsLocalReduction.tupleCaseCons ⟨_, ?_⟩ ⟨_, ?_⟩ _ _ <;> completed)))
    | _ => throwError "No local reduction rule for this expression"

syntax "head_step" : tactic
syntax "head_context_step" : tactic

macro_rules
  | `(tactic| head_step) => `(tactic| first
    | (apply IsHeadReduction.context .hole; local_step)
    | head_context_step)

elab_rules : tactic
  | `(tactic| head_context_step) => withMainContext do
    match ← sourceConstructor with
    | ``Lot.Expr.app => evalTactic (← `(tactic| first
      | (apply IsHeadReduction.appRight; completed; head_step)
      | (apply IsHeadReduction.appLeft; head_step)))
    | ``Lot.Expr.choice => evalTactic (← `(tactic| apply IsHeadReduction.choiceLeft; head_step))
    | ``Lot.Expr.split => evalTactic (← `(tactic| apply IsHeadReduction.splitBody; head_step))
    | ``Lot.Expr.cons => evalTactic (← `(tactic| first
      | (apply IsHeadReduction.consRight; completed; head_step)
      | (apply IsHeadReduction.consLeft; head_step)))
    | ``Lot.Expr.tupleCase => evalTactic (← `(tactic| apply IsHeadReduction.tupleCaseBody; head_step))
    | ``Lot.Expr.index => evalTactic (← `(tactic| first
      | (apply IsHeadReduction.indexRight; completed; head_step)
      | (apply IsHeadReduction.indexLeft; head_step)))
    | ``Lot.Expr.intOp => evalTactic (← `(tactic| first
      | (apply IsHeadReduction.intOpRight; completed; head_step)
      | (apply IsHeadReduction.intOpLeft; head_step)))
    | _ => throwError "No head reduction context for this expression"

syntax "reduction_step" : tactic
macro_rules
  | `(tactic| reduction_step) => `(tactic| first
    | (refine IsReduction.choiceFail .hole ⟨_, ?_⟩; completed)
    | (apply IsReduction.context .hole; head_step)
    | (apply IsReduction.choiceRight; completed; reduction_step))

syntax "derive_result" : tactic
macro_rules
  | `(tactic| derive_result) => `(tactic| solve |
    repeat
      first
      | exact Relation.ReflTransGen.refl
      | (refine Relation.ReflTransGen.head (by reduction_step) ?_
         try dsimp [Lot.Expr.betaReduce, Lot.Expr.subst, Lot.Expr.shift, shiftIndex, IntOp.eval]))

end Lot.Examples.ReductionTactics
