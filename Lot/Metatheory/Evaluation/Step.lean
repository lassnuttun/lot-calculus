module

public import Lot.Evaluation.Step
public import Lot.Metatheory.Induction

@[expose] public section

namespace Lot

def Expr.IsChoice : Expr → Prop
  | .choice _ _ | .choiceSaved _ _ _ => True
  | _ => False

/-! ## Final forms do not step -/

@[simp] theorem Expr.outcome_fail (σ : Store) : Expr.fail.outcome σ = .stuck := rfl

@[simp] theorem Expr.outcome_val (v : Value) (σ : Store) : (Expr.val v).outcome σ = .stuck := rfl

@[simp] theorem Expr.step_fail (σ : Store) : Expr.fail.step σ = none := rfl

@[simp] theorem Expr.step_val (v : Value) (σ : Store) : (Expr.val v).step σ = none := rfl

@[simp] theorem Expr.step_choice_val (v : Value) (e : Expr) (σ : Store) :
    (Expr.choice (.val v) e).step σ = none := rfl

theorem IsHeadForm.step_eq_none {e : Expr} (h : IsHeadForm e) (σ : Store) : e.step σ = none := by
  cases h <;> rfl

/-! ## Completeness: every reduction is computed by `step` -/

theorem Outcome.wait_eq {o : Expr → Expr} {a : Expr} {r : Outcome} (hc : ¬ a.IsChoice)
    (hf : a ≠ .fail) :
    r.wait o a = match r with
      | .stuck => .stuck
      | .fail => .fail
      | .choice e₁ e₂ => .choice (o e₁) (o e₂)
      | .step (e', σ') => .step (o e', σ') := by
  unfold Outcome.wait
  split
  · exact (hf rfl).elim
  · exact (hc trivial).elim
  · exact (hc trivial).elim
  · rfl

theorem OrdinaryCtx.plug_not_isChoice (O : OrdinaryCtx) {e : Expr} (hc : ¬ e.IsChoice) :
    ¬ (O.plug e).IsChoice := by
  cases O <;> simp_all [OrdinaryCtx.plug, Expr.IsChoice]

theorem OrdinaryCtx.outcome_step (O : OrdinaryCtx) {e e' : Expr} {σ σ' : Store}
    (hc : ¬ e.IsChoice) (h : e.outcome σ = .step (e', σ')) :
    (O.plug e).outcome σ = .step (O.plug e', σ') := by
  induction O with
  | hole => exact h
  | appFun O _ ih | appArg _ O ih | fixArg O ih | intOpLeft _ O _ ih | intOpRight _ _ O ih
  | indexTuple O _ ih | indexPos _ O ih | consHead O _ ih | consTail _ O ih | refArg O ih
  | derefArg O ih | assignLoc O _ ih | assignVal _ O ih =>
    have hc' := O.plug_not_isChoice hc
    have hf : O.plug e ≠ .fail := fun hf => by simp [hf] at ih
    simp only [OrdinaryCtx.plug, Expr.outcome]
    split <;> simp_all [Outcome.wait_eq]

theorem OrdinaryCtx.outcome_fail {O : OrdinaryCtx} (hO : O ≠ .hole) (σ : Store) :
    (O.plug .fail).outcome σ = .fail := by
  induction O with
  | hole => exact (hO rfl).elim
  | appFun O _ ih | appArg _ O ih | fixArg O ih | intOpLeft _ O _ ih | intOpRight _ _ O ih
  | indexTuple O _ ih | indexPos _ O ih | consHead O _ ih | consTail _ O ih | refArg O ih
  | derefArg O ih | assignLoc O _ ih | assignVal _ O ih =>
    by_cases hh : O = .hole
    · subst hh
      rfl
    · have ih := ih hh
      have hc' := O.plug_not_isChoice (e := .fail) id
      have hf : O.plug .fail ≠ .fail := fun hf => by simp [hf] at ih
      simp only [OrdinaryCtx.plug, Expr.outcome]
      split <;> simp_all [Outcome.wait_eq]

theorem OrdinaryCtx.outcome_choice {O : OrdinaryCtx} (hO : O ≠ .hole) (e₁ e₂ : Expr) (σ : Store) :
    (O.plug (.choice e₁ e₂)).outcome σ = .choice (O.plug e₁) (O.plug e₂) := by
  induction O with
  | hole => exact (hO rfl).elim
  | appFun O _ ih | appArg _ O ih | fixArg O ih | intOpLeft _ O _ ih | intOpRight _ _ O ih
  | indexTuple O _ ih | indexPos _ O ih | consHead O _ ih | consTail _ O ih | refArg O ih
  | derefArg O ih | assignLoc O _ ih | assignVal _ O ih =>
    by_cases hh : O = .hole
    · subst hh
      rfl
    · have ih := ih hh
      have hc' : ¬ (O.plug (.choice e₁ e₂)).IsChoice := by
        cases O <;> simp_all [OrdinaryCtx.plug, Expr.IsChoice]
      have hf : O.plug (.choice e₁ e₂) ≠ .fail := fun hf => by simp [hf] at ih
      simp only [OrdinaryCtx.plug, Expr.outcome]
      split <;> simp_all [Outcome.wait_eq]

theorem Outcome.operand_eq {r : Outcome} {b : Expr → Expr} {σ σ' : Store} {a' : Expr}
    (h : r.toConfig σ = some (a', σ')) : r.operand σ b = .step (b a', σ') := by
  simp [Outcome.operand, h]

theorem IsLocalReduction.not_isChoice {c c' : Config} (h : IsLocalReduction c c') :
    ¬ c.1.IsChoice := by
  cases h <;> exact id

mutual
  theorem IsLocalReduction.outcome_eq {c c' : Config} :
      IsLocalReduction c c' → c.1.outcome c.2 = .step c'
    | .beta _ _ => rfl
    | .fixUnfold _ => rfl
    | .intOpEval _ _ _ => rfl
    | .indexEval _ _ => rfl
    | .consTuple _ _ => rfl
    | .alloc _ => rfl
    | .deref _ _ h => by simp [Expr.outcome, h]
    | .assign _ _ h => by simp [Expr.outcome, h]
    | .splitFail _ _ => rfl
    | .splitValue _ _ _ => rfl
    | .splitChoice _ _ _ _ => rfl
    | .splitCommitValue _ _ _ _ => rfl
    | .splitCommitChoice _ _ _ _ _ => rfl
    | .splitRollback _ _ _ => rfl
    | .enterSplit f g h => by
        have ih := h.step_eq_some
        simp only [Expr.outcome]
        split
        · simp at ih
        · simp at ih
        · simp at ih
        · exact Outcome.operand_eq ih
    | .insideSplit σ₀ f g h => by
        have ih := h.step_eq_some
        simp only [Expr.outcome]
        split
        · simp at ih
        · simp at ih
        · simp at ih
        · exact Outcome.operand_eq ih

  theorem IsReduction.step_eq_some {c c' : Config} :
      IsReduction c c' → c.1.step c.2 = some c'
    | .ordinary O h => by
        simp only [Expr.step, O.outcome_step h.not_isChoice h.outcome_eq, Outcome.toConfig]
    | .ordinaryFail O hO => by simp only [Expr.step, OrdinaryCtx.outcome_fail hO, Outcome.toConfig]
    | .ordinaryChoice O hO _ _ => by
        simp only [Expr.step, OrdinaryCtx.outcome_choice hO, Outcome.toConfig]
    | .choiceFail _ => rfl
    | .choiceExpose _ _ _ => rfl
    | .choiceCommitValue _ _ _ => rfl
    | .choiceCommitChoice _ _ _ _ => rfl
    | .choiceRollback _ _ => rfl
    | .enterChoice b h => by
        have ih := h.step_eq_some
        simp only [Expr.step, Expr.outcome]
        split
        · simp at ih
        · simp at ih
        · rw [Outcome.operand_eq ih]
          rfl
    | .insideChoice σ₀ b h => by
        have ih := h.step_eq_some
        simp only [Expr.step, Expr.outcome]
        split
        · simp at ih
        · simp at ih
        · simp at ih
        · rw [Outcome.operand_eq ih]
          rfl
end

/-! ## Soundness: every step computed by `step` is a reduction -/

/-- The expression has the form that its outcome says. -/
def Outcome.IsSound (e : Expr) (σ : Store) : Outcome → Prop
  | .stuck => True
  | .fail => ∃ O : OrdinaryCtx, O ≠ .hole ∧ e = O.plug .fail
  | .choice e₁ e₂ => ∃ (O : OrdinaryCtx) (a b : Expr),
      O ≠ .hole ∧ e = O.plug (.choice a b) ∧ e₁ = O.plug a ∧ e₂ = O.plug b
  | .step (e', σ') => IsReduction (e, σ) (e', σ') ∧ (¬ e.IsChoice →
      ∃ (O : OrdinaryCtx) (r r' : Expr),
        e = O.plug r ∧ e' = O.plug r' ∧ IsLocalReduction (r, σ) (r', σ'))

theorem Outcome.IsSound.ofLocal {e e' : Expr} {σ σ' : Store}
    (h : IsLocalReduction (e, σ) (e', σ')) : Outcome.IsSound e σ (.step (e', σ')) :=
  ⟨.ordinary .hole h, fun _ => ⟨.hole, e, e', rfl, rfl, h⟩⟩

theorem Outcome.IsSound.reduction {e : Expr} {σ : Store} {r : Outcome} {c : Config}
    (h : r.IsSound e σ) (hr : r.toConfig σ = some c) : IsReduction (e, σ) c := by
  cases r with
  | stuck => cases hr
  | fail =>
    obtain ⟨O, hO, rfl⟩ := h
    cases hr
    exact .ordinaryFail O hO
  | choice e₁ e₂ =>
    obtain ⟨O, a, b, hO, rfl, rfl, rfl⟩ := h
    cases hr
    exact .ordinaryChoice O hO a b
  | step c' =>
    cases hr
    exact h.1

theorem Outcome.IsSound.wait {o : Expr → Expr} {a : Expr} {σ : Store} {r : Outcome}
    (k : OrdinaryCtx → OrdinaryCtx) (hne : ∀ O, k O ≠ .hole)
    (hk : ∀ O x, (k O).plug x = o (O.plug x)) (h : r.IsSound a σ) :
    (r.wait o a).IsSound (o a) σ := by
  unfold Outcome.wait
  split
  · exact ⟨k .hole, hne _, (hk .hole .fail).symm⟩
  · exact ⟨k .hole, _, _, hne _, (hk .hole _).symm, (hk .hole _).symm, (hk .hole _).symm⟩
  · trivial
  next hf hc hs =>
    cases r with
    | stuck => trivial
    | fail =>
      obtain ⟨O, _, rfl⟩ := h
      exact ⟨k O, hne O, (hk O _).symm⟩
    | choice e₁ e₂ =>
      obtain ⟨O, x, y, _, rfl, rfl, rfl⟩ := h
      exact ⟨k O, x, y, hne O, (hk O _).symm, (hk O _).symm, (hk O _).symm⟩
    | step c =>
      obtain ⟨e', σ'⟩ := c
      have ha : ¬ a.IsChoice := by
        cases a with
        | choice x y => exact (hc x y rfl).elim
        | choiceSaved σ₀ x y => exact (hs σ₀ x y rfl).elim
        | _ => exact id
      obtain ⟨O, x, x', rfl, rfl, hl⟩ := h.2 ha
      have he : IsReduction ((k O).plug x, σ) ((k O).plug x', σ') := .ordinary (k O) hl
      simp only [hk] at he
      exact ⟨he, fun _ => ⟨k O, x, x', (hk O x).symm, (hk O x').symm, hl⟩⟩

theorem Outcome.IsSound.operand {e : Expr} {σ : Store} {r : Outcome} {b : Expr → Expr}
    (h : ∀ {a' : Expr} {σ' : Store}, r.toConfig σ = some (a', σ') →
      Outcome.IsSound e σ (.step (b a', σ'))) : (r.operand σ b).IsSound e σ := by
  unfold Outcome.operand
  split
  next a' σ' hr => exact h hr
  next => trivial

theorem Expr.outcome_sound (e : Expr) (σ : Store) : (e.outcome σ).IsSound e σ := by
  induction e with
  | app f a ihf iha =>
    simp only [Expr.outcome]
    split
    · split
      · split
        · exact .ofLocal (.beta _ _)
        · trivial
      · exact iha.wait (.appArg _ ·) nofun (fun _ _ => rfl)
    · exact ihf.wait (.appFun · a) nofun (fun _ _ => rfl)
  | fix a iha =>
    simp only [Expr.outcome]
    split
    · exact .ofLocal (.fixUnfold _)
    · trivial
    · exact iha.wait .fixArg nofun (fun _ _ => rfl)
  | intOp op a b iha ihb =>
    simp only [Expr.outcome]
    split
    · split
      · split
        · exact .ofLocal (.intOpEval _ _ _)
        · trivial
      · exact ihb.wait (.intOpRight op _ ·) nofun (fun _ _ => rfl)
    · exact iha.wait (.intOpLeft op · b) nofun (fun _ _ => rfl)
  | index a i iha ihi =>
    simp only [Expr.outcome]
    split
    · split
      · split
        · exact .ofLocal (.indexEval _ _)
        · trivial
      · exact ihi.wait (.indexPos _ ·) nofun (fun _ _ => rfl)
    · exact iha.wait (.indexTuple · i) nofun (fun _ _ => rfl)
  | cons a b iha ihb =>
    simp only [Expr.outcome]
    split
    · split
      · exact .ofLocal (.consTuple _ _)
      · trivial
      · exact ihb.wait (.consTail _ ·) nofun (fun _ _ => rfl)
    · exact iha.wait (.consHead · b) nofun (fun _ _ => rfl)
  | ref a iha =>
    simp only [Expr.outcome]
    split
    · exact .ofLocal (.alloc _)
    · exact iha.wait .refArg nofun (fun _ _ => rfl)
  | deref a iha =>
    simp only [Expr.outcome]
    split
    · split
      next v hv => exact .ofLocal (.deref _ v hv)
      next => trivial
    · trivial
    · exact iha.wait .derefArg nofun (fun _ _ => rfl)
  | assign a b iha ihb =>
    simp only [Expr.outcome]
    split
    · split
      · split
        · split
          next hℓ => exact .ofLocal (.assign _ _ hℓ)
          next => trivial
        · trivial
      · exact ihb.wait (.assignVal _ ·) nofun (fun _ _ => rfl)
    · exact iha.wait (.assignLoc · b) nofun (fun _ _ => rfl)
  | split a f g iha =>
    simp only [Expr.outcome]
    split
    · exact .ofLocal (.splitFail _ _)
    · exact .ofLocal (.splitValue _ _ _)
    · exact .ofLocal (.splitChoice _ _ _ _)
    · exact .operand fun hr => .ofLocal (.enterSplit f g (iha.reduction hr))
  | splitSaved σ₀ a f g iha =>
    simp only [Expr.outcome]
    split
    · exact .ofLocal (.splitCommitValue _ _ _ _)
    · exact .ofLocal (.splitCommitChoice _ _ _ _ _)
    · exact .ofLocal (.splitRollback _ _ _)
    · exact .operand fun hr => .ofLocal (.insideSplit σ₀ f g (iha.reduction hr))
  | choice a b iha =>
    simp only [Expr.outcome]
    split
    · exact ⟨.choiceFail _, fun hc => (hc trivial).elim⟩
    · exact ⟨.choiceExpose _ _ _, fun hc => (hc trivial).elim⟩
    · exact .operand fun hr => ⟨.enterChoice b (iha.reduction hr), fun hc => (hc trivial).elim⟩
  | choiceSaved σ₀ a b iha =>
    simp only [Expr.outcome]
    split
    · exact ⟨.choiceCommitValue _ _ _, fun hc => (hc trivial).elim⟩
    · exact ⟨.choiceCommitChoice _ _ _ _, fun hc => (hc trivial).elim⟩
    · exact ⟨.choiceRollback _ _, fun hc => (hc trivial).elim⟩
    · exact .operand fun hr => ⟨.insideChoice σ₀ b (iha.reduction hr), fun hc => (hc trivial).elim⟩
  | _ => trivial

theorem Expr.step_sound {e : Expr} {σ : Store} {c : Config} (h : e.step σ = some c) :
    IsReduction (e, σ) c :=
  (e.outcome_sound σ).reduction h

theorem Expr.step_eq_some_iff {e : Expr} {σ : Store} {c : Config} :
    e.step σ = some c ↔ IsReduction (e, σ) c :=
  ⟨Expr.step_sound, IsReduction.step_eq_some⟩

end Lot
