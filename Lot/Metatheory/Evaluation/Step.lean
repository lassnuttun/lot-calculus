module

public import Lot.Metatheory.Evaluation.Head

@[expose] public section

namespace Lot

theorem Value.step_eq_none (v : Value) : (Expr.val v).step = none := rfl

theorem Expr.step_choice_fail (v : Value) :
    (Expr.choice (.val v) .fail).step = some (.val v) := rfl

theorem Expr.step_choice {v : Value} {t : Expr} (ht : t ≠ .fail) :
    (Expr.choice (.val v) t).step = t.step.map (.choice (.val v)) := by
  cases t <;> first | rfl | contradiction

theorem ValueCtx.step_plug {e e' : Expr} (R : ValueCtx)
    (h : e.step = some e') : (R.plug e).step = some (R.plug e') := by
  induction R with
  | hole => exact h
  | choiceRight v R ih =>
    have hn : R.plug e ≠ .fail := by
      intro he
      rw [he] at ih
      cases ih
    simp [ValueCtx.plug, Expr.step_choice hn, ih]

theorem IsReduction.step_eq_some {e e' : Expr} (h : IsReduction e e') :
    e.step = some e' := by
  cases h with
  | context R h =>
    apply R.step_plug
    unfold Expr.step
    rw [h.headStep_eq_some]
  | choiceFail R v => exact R.step_plug (Expr.step_choice_fail v)

theorem Expr.step_sound {e e' : Expr} (h : e.step = some e') : IsReduction e e' := by
  induction e generalizing e' with
  | choice a t _ iht =>
    cases hh : (Expr.choice a t).headStep with
    | some r =>
      have hr : (Expr.choice a t).step = some r := by
        unfold Expr.step
        rw [hh]
      have heq := Option.some.inj (hr.symm.trans h)
      subst e'
      exact .context .hole (Expr.headStep_eq_some_iff.mp hh)
    | none =>
      cases a with
      | val v =>
        by_cases ht : t = .fail
        · subst t
          rw [Expr.step_choice_fail] at h
          cases h
          exact .choiceFail .hole v
        · rw [Expr.step_choice ht] at h
          cases hs : t.step with
          | none => simp [hs] at h
          | some t' =>
            simp only [hs, Option.map_some, Option.some.injEq] at h
            subst e'
            exact (iht hs).choiceRight v
      | _ => simp [Expr.step, hh] at h
  | _ =>
    unfold Expr.step at h
    split at h
    · cases h
      exact .context .hole (Expr.headStep_eq_some_iff.mp ‹_›)
    · contradiction

theorem Expr.step_eq_some_iff {e e' : Expr} : e.step = some e' ↔ IsReduction e e' :=
  ⟨Expr.step_sound, IsReduction.step_eq_some⟩

end Lot
