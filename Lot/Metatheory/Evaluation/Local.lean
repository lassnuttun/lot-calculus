module

public import Lot.Evaluation.Step
public import Lot.Metatheory.Evaluation.Forms

@[expose] public section

namespace Lot

theorem Expr.localStep_sound {e e' : Expr} (h : e.localStep = some e') :
    IsLocalReduction e e' := by
  unfold Expr.localStep at h
  split at h
  all_goals try split at h
  all_goals try simp only [Bool.and_eq_true, Expr.isSingle_iff, Expr.isTupleValue_iff] at *
  all_goals simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst_vars
  all_goals repeat (first | cases ‹_ ∧ _›)
  all_goals first
    | exact .choiceFail _
    | (refine .choiceExpose ⟨_, ?_⟩ _ _; assumption)
    | exact .appFail _
    | (refine .appFunctions ⟨_, ?_⟩ _ _; assumption)
    | (refine .argFail ⟨_, ?_⟩; assumption)
    | (refine .appArguments ⟨_, ?_⟩ ⟨_, ?_⟩ _ <;> assumption)
    | (refine .beta _ ⟨_, ?_⟩; assumption)
    | exact .fixFail
    | (refine .fixChoices ⟨_, ?_⟩ _; assumption)
    | exact .fixUnfold _
    | exact .intOpLeftFail _ _
    | (refine .intOpLeftChoices _ ⟨_, ?_⟩ _ _; assumption)
    | (refine .intOpRightFail _ ⟨_, ?_⟩; assumption)
    | (refine .intOpRightChoices _ ⟨_, ?_⟩ ⟨_, ?_⟩ _ <;> assumption)
    | exact .intOpEval _ _ _
    | exact .indexTupleFail _
    | (refine .indexTupleChoices ⟨_, ?_⟩ _ _; assumption)
    | (refine .indexPositionFail ⟨_, ?_⟩; assumption)
    | (refine .indexPositionChoices ⟨_, ?_⟩ ⟨_, ?_⟩ _ <;> assumption)
    | (refine .indexNegative ⟨_, ?_⟩ _; assumption)
    | exact .indexEmpty _
    | (refine .indexZero ⟨_, ?_⟩ ⟨_, ?_⟩ <;> assumption)
    | (refine .indexSucc ⟨_, ?_⟩ ⟨_, ?_⟩ _ <;> assumption)
    | exact .splitFail _ _
    | (refine .splitSingle ⟨_, ?_⟩ _ _; assumption)
    | (refine .splitChoice ⟨_, ?_⟩ _ _ _; assumption)
    | exact .consFail _
    | (refine .consHeads ⟨_, ?_⟩ _ _; assumption)
    | (refine .consTailFail ⟨_, ?_⟩; assumption)
    | (refine .consTails ⟨_, ?_⟩ ⟨_, ?_⟩ _ <;> assumption)
    | exact .tupleCaseFail _ _
    | (refine .tupleCaseChoices ⟨_, ?_⟩ _ _ _; assumption)
    | exact .tupleCaseEmpty _ _
    | (refine .tupleCaseCons ⟨_, ?_⟩ ⟨_, ?_⟩ _ _ <;> assumption)

theorem IsLocalReduction.localStep_eq_some {e e' : Expr} (h : IsLocalReduction e e') :
    e.localStep = some e' := by
  have single_bool (v : Single) := v.property.isSingle
  have tuple_bool (t : TupleValue) := t.property.isTupleValue
  have single_ne_fail (v : Single) := v.property.ne_fail
  have single_ne_choice (v : Single) (a b : Expr) := v.property.ne_choice (a := a) (b := b)
  have tuple_ne_fail (t : TupleValue) := (IsSingle.tuple t.property).ne_fail
  have tuple_ne_choice (t : TupleValue) (a b : Expr) :=
    (IsSingle.tuple t.property).ne_choice (a := a) (b := b)
  cases h <;>
    simp [Expr.localStep, single_bool, tuple_bool, single_ne_fail, single_ne_choice,
      tuple_ne_fail, tuple_ne_choice, ← Int.negSucc_eq]

theorem Expr.localStep_eq_some_iff {e e' : Expr} :
    e.localStep = some e' ↔ IsLocalReduction e e' :=
  ⟨Expr.localStep_sound, IsLocalReduction.localStep_eq_some⟩

theorem IsSingle.localStep_eq_none {e : Expr} (h : IsSingle e) : e.localStep = none := by
  cases h with
  | unit => rfl
  | int => rfl
  | lam => rfl
  | tuple h =>
    cases h with
    | nil => rfl
    | cons h t =>
      have hh := h.isSingle
      have ht := t.isSingle
      rename_i head tail
      cases head <;> cases tail <;> simp_all [Expr.isSingle, Expr.localStep]

theorem IsHeadForm.localStep_eq_none {e : Expr} (h : IsHeadForm e) :
    e.localStep = none := by
  cases h with
  | fail => rfl
  | single h => exact h.localStep_eq_none
  | choice tail h => simp [Expr.localStep, h.ne_fail, h.ne_choice]

end Lot
