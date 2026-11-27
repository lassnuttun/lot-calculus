module

public import Lot.Evaluation.Step
public import Lot.Metatheory.Induction

@[expose] public section

namespace Lot

/-! ## Final forms do not step -/

@[simp] theorem Expr.step_fail (σ : Store) : Expr.fail.step σ = none := rfl

@[simp] theorem Expr.step_val (v : Value) (σ : Store) : (Expr.val v).step σ = none := rfl

@[simp] theorem Expr.step_choice_val (v : Value) (e : Expr) (σ : Store) :
    (Expr.choice (.val v) e).step σ = none := rfl

theorem IsHeadForm.step_eq_none {e : Expr} (h : IsHeadForm e) (σ : Store) : e.step σ = none := by
  cases h <;> rfl

/-! ## Completeness: every reduction is computed by `step` -/

theorem OrdinaryCtx.stepAt_of_step_eq_some (O : OrdinaryCtx) {e e' : Expr} {σ σ' : Store}
    (h : e.step σ = some (e', σ')) : O.stepAt e (e.step σ) σ = some (O.plug e', σ') := by
  unfold OrdinaryCtx.stepAt
  split
  · simp at h
  · simp at h
  · simp [h]

theorem OrdinaryCtx.step_plug (O : OrdinaryCtx) {e e' : Expr} {σ σ' : Store}
    (h : e.step σ = some (e', σ')) : (O.plug e).step σ = some (O.plug e', σ') := by
  cases O <;> simp only [OrdinaryCtx.plug, Expr.step] <;> split <;>
    first
    | simp at h
    | exact OrdinaryCtx.stepAt_of_step_eq_some _ h

theorem EvalCtx.step_plug (E : EvalCtx) {e e' : Expr} {σ σ' : Store}
    (h : e.step σ = some (e', σ')) : (E.plug e).step σ = some (E.plug e', σ') := by
  induction E with
  | hole => exact h
  | ordinary O E ih => exact O.step_plug ih
  | choiceSaved σ₀ E b ih | splitSaved σ₀ E f g ih =>
    simp only [EvalCtx.plug, Expr.step]
    split
    all_goals first
      | (rename_i heq; rw [heq] at ih; simp at ih)
      | simp [ih]

theorem IsReduction.step_eq_some {c c' : Config} (h : IsReduction c c') : c.1.step c.2 = some c' := by
  induction h with
  | ordinaryFail O | ordinaryChoice O => cases O <;> rfl
  | deref ℓ v h => simp [Expr.step, h]
  | assign ℓ v h => simp [Expr.step, h]
  | context E _ ih => exact E.step_plug ih
  | enterChoice b _ ih | enterSplit f g _ ih =>
    dsimp only at ih ⊢
    simp only [Expr.step]
    split
    all_goals first
      | simp at ih
      | simp [ih]
  | _ => rfl

/-! ## Soundness: every step computed by `step` is a reduction -/

theorem OrdinaryCtx.stepAt_sound (O : OrdinaryCtx) {e : Expr} {σ : Store} {c : Config}
    (ih : ∀ {c : Config}, e.step σ = some c → IsReduction (e, σ) c)
    (h : O.stepAt e (e.step σ) σ = some c) : IsReduction (O.plug e, σ) c := by
  unfold OrdinaryCtx.stepAt at h
  split at h
  · cases h
    exact .ordinaryFail O
  · cases h
    exact .ordinaryChoice O _ _
  · obtain ⟨⟨e', σ'⟩, he, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .context (.ordinary O .hole) (ih he)

theorem Expr.step_sound {e : Expr} {σ : Store} {c : Config} (h : e.step σ = some c) :
    IsReduction (e, σ) c := by
  induction e generalizing c with
  | app f a ihf iha =>
    simp only [Expr.step] at h
    split at h
    · split at h
      · split at h
        · cases h
          exact .beta _ _
        · cases h
      · exact (OrdinaryCtx.appArg _).stepAt_sound iha h
    · exact (OrdinaryCtx.appFun a).stepAt_sound ihf h
  | fix a iha =>
    simp only [Expr.step] at h
    split at h
    · cases h
      exact .fixUnfold _
    · cases h
    · exact OrdinaryCtx.fixArg.stepAt_sound iha h
  | intOp op a b iha ihb =>
    simp only [Expr.step] at h
    split at h
    · split at h
      · split at h
        · cases h
          exact .intOpEval _ _ _
        · cases h
      · exact (OrdinaryCtx.intOpRight op _).stepAt_sound ihb h
    · exact (OrdinaryCtx.intOpLeft op b).stepAt_sound iha h
  | index a i iha ihi =>
    simp only [Expr.step] at h
    split at h
    · split at h
      · split at h <;> cases h
        · exact .indexNegative _ _
        · exact .indexEmpty _
        · exact .indexZero _ _
        · exact .indexSucc _ _ _
      · exact (OrdinaryCtx.indexPos _).stepAt_sound ihi h
    · exact (OrdinaryCtx.indexTuple i).stepAt_sound iha h
  | cons a b iha ihb =>
    simp only [Expr.step] at h
    split at h
    · split at h
      · cases h
        exact .consTuple _ _
      · cases h
      · exact (OrdinaryCtx.consTail _).stepAt_sound ihb h
    · exact (OrdinaryCtx.consHead b).stepAt_sound iha h
  | tupleCase a f g iha =>
    simp only [Expr.step] at h
    split at h
    · cases h
      exact .tupleCaseEmpty _ _
    · cases h
      exact .tupleCaseCons _ _ _ _
    · cases h
    · exact (OrdinaryCtx.tupleCaseArg f g).stepAt_sound iha h
  | ref a iha =>
    simp only [Expr.step] at h
    split at h
    · cases h
      exact .alloc _
    · exact OrdinaryCtx.refArg.stepAt_sound iha h
  | deref a iha =>
    simp only [Expr.step] at h
    split at h
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .deref _ v hv
    · cases h
    · exact OrdinaryCtx.derefArg.stepAt_sound iha h
  | assign a b iha ihb =>
    simp only [Expr.step] at h
    split at h
    · split at h
      · split at h
        · split at h
          · cases h
            exact .assign _ _ ‹_›
          · cases h
        · cases h
      · exact (OrdinaryCtx.assignVal _).stepAt_sound ihb h
    · exact (OrdinaryCtx.assignLoc b).stepAt_sound iha h
  | choice a b iha =>
    simp only [Expr.step] at h
    split at h
    · cases h
      exact .choiceFail _
    · cases h
      exact .choiceExpose _ _ _
    · obtain ⟨⟨a', σ'⟩, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .enterChoice b (iha ha)
  | split a f g iha =>
    simp only [Expr.step] at h
    split at h
    · cases h
      exact .splitFail _ _
    · cases h
      exact .splitValue _ _ _
    · cases h
      exact .splitChoice _ _ _ _
    · obtain ⟨⟨a', σ'⟩, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .enterSplit f g (iha ha)
  | choiceSaved σ₀ a b iha =>
    simp only [Expr.step] at h
    split at h
    · cases h
      exact .choiceCommitValue _ _ _
    · cases h
      exact .choiceCommitChoice _ _ _ _
    · cases h
      exact .choiceRollback _ _
    · obtain ⟨⟨a', σ'⟩, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .context (.choiceSaved σ₀ .hole b) (iha ha)
  | splitSaved σ₀ a f g iha =>
    simp only [Expr.step] at h
    split at h
    · cases h
      exact .splitCommitValue _ _ _ _
    · cases h
      exact .splitCommitChoice _ _ _ _ _
    · cases h
      exact .splitRollback _ _ _
    · obtain ⟨⟨a', σ'⟩, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .context (.splitSaved σ₀ .hole f g) (iha ha)
  | _ => simp [Expr.step] at h

theorem Expr.step_eq_some_iff {e : Expr} {σ : Store} {c : Config} :
    e.step σ = some c ↔ IsReduction (e, σ) c :=
  ⟨Expr.step_sound, IsReduction.step_eq_some⟩

end Lot
