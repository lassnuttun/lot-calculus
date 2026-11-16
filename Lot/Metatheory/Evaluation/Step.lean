module

public import Lot.Metatheory.Evaluation.Head

@[expose] public section

namespace Lot

theorem IsSingle.step_eq_none {e : Expr} (h : IsSingle e) : e.step = none := by
  rw [Expr.step, h.headStep_eq_none]
  have hs := h.isSingle
  cases e <;> simp_all [Expr.isSingle]

theorem Expr.step_choice {v t : Expr} (h : IsSingle v) :
    (Expr.choice v t).step = if t = .fail then some v else t.step.map (.choice v) := by
  cases t <;> simp [Expr.step, (IsHeadForm.choice _ h).headStep_eq_none, h.isSingle]

theorem ValueCtx.step_plug {e e' : Expr} (R : ValueCtx)
    (h : e.step = some e') : (R.plug e).step = some (R.plug e') := by
  induction R with
  | hole => exact h
  | choiceRight v hv R ih =>
    simp only [ValueCtx.plug, Expr.step_choice hv]
    have hn : R.plug e ≠ .fail := by
      intro he
      simp [he, Expr.step, Expr.headStep] at ih
    simp [hn, ih]

theorem IsReduction.step_eq_some {e e' : Expr} (h : IsReduction e e') :
    e.step = some e' := by
  cases h with
  | context R h =>
    apply R.step_plug
    unfold Expr.step
    rw [h.headStep_eq_some]
  | choiceFail R v =>
    apply R.step_plug
    simp [Expr.step_choice v.property]

theorem Expr.step_sound {e e' : Expr} (h : e.step = some e') : IsReduction e e' := by
  induction e generalizing e' with
  | choice v t _ iht =>
    cases hh : (Expr.choice v t).headStep with
    | some r =>
      have hr : (Expr.choice v t).step = some r := by
        unfold Expr.step
        rw [hh]
      have heq := Option.some.inj (hr.symm.trans h)
      subst e'
      exact .context .hole (Expr.headStep_eq_some_iff.mp hh)
    | none =>
      by_cases hv : v.isSingle = true
      · rw [Expr.step_choice (Expr.isSingle_iff.mp hv)] at h
        split at h
        · subst t
          cases h
          exact .choiceFail .hole ⟨v, Expr.isSingle_iff.mp hv⟩
        · cases hs : t.step with
          | none => simp [hs] at h
          | some t' =>
            simp only [hs, Option.map_some, Option.some.injEq] at h
            subst e'
            exact (iht hs).choiceRight v (Expr.isSingle_iff.mp hv)
      · cases t <;> simp [Expr.step, hh, hv] at h
  | _ =>
    unfold Expr.step at h
    split at h
    · cases h
      exact .context .hole (Expr.headStep_eq_some_iff.mp ‹_›)
    · contradiction

theorem Expr.step_eq_some_iff {e e' : Expr} : e.step = some e' ↔ IsReduction e e' :=
  ⟨Expr.step_sound, IsReduction.step_eq_some⟩

end Lot
