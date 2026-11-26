module

public import Lot.Metatheory.Evaluation.Local
public import Lot.Metatheory.Congruence
public import Lot.Metatheory.Induction

@[expose] public section

namespace Lot

theorem IsHeadForm.headStep_eq_none {e : Expr} (h : IsHeadForm e) :
    e.headStep = none := by
  cases h <;> rfl

theorem IsLocalReduction.headStep_eq_localStep {e e' : Expr} (h : IsLocalReduction e e') :
    e.headStep = e.localStep := by
  cases h <;> rfl

theorem IsLocalReduction.headStep_eq_some {e e' : Expr} (h : IsLocalReduction e e') :
    e.headStep = some e' :=
  h.headStep_eq_localStep.trans (Expr.localStep_eq_some_iff.mpr h)

theorem HeadCtx.headStep_plug {e e' : Expr} (H : HeadCtx)
    (h : e.headStep = some e') : (H.plug e).headStep = some (H.plug e') := by
  induction H with
  | hole => exact h
  | _ => simp_all [HeadCtx.plug, Expr.headStep]

theorem IsHeadReduction.headStep_eq_some {e e' : Expr} (h : IsHeadReduction e e') :
    e.headStep = some e' := by
  cases h with
  | context H h => exact H.headStep_plug h.headStep_eq_some

theorem Expr.headStep_sound {e e' : Expr} (h : e.headStep = some e') :
    IsHeadReduction e e' := by
  have local_sound {a b : Expr} (h : a.localStep = some b) : IsHeadReduction a b :=
    .context .hole (Expr.localStep_eq_some_iff.mp h)
  induction e generalizing e' with
  | app a b iha ihb =>
    rw [Expr.headStep.eq_def] at h
    dsimp only at h
    split at h
    · cases h
      exact (iha ‹_›).appLeft b
    · split at h
      · split at h
        · cases h
          exact (ihb ‹_›).appRight _
        · exact local_sound h
      · exact local_sound h
  | index a b iha ihb =>
    rw [Expr.headStep.eq_def] at h
    dsimp only at h
    split at h
    · cases h
      exact (iha ‹_›).indexLeft b
    · split at h
      · split at h
        · cases h
          exact (ihb ‹_›).indexRight _
        · exact local_sound h
      · exact local_sound h
  | cons a b iha ihb =>
    rw [Expr.headStep.eq_def] at h
    dsimp only at h
    split at h
    · cases h
      exact (iha ‹_›).consLeft b
    · split at h
      · split at h
        · cases h
          exact (ihb ‹_›).consRight _
        · exact local_sound h
      · exact local_sound h
  | intOp op a b iha ihb =>
    rw [Expr.headStep.eq_def] at h
    dsimp only at h
    split at h
    · cases h
      exact (iha ‹_›).intOpLeft op b
    · split at h
      · split at h
        · cases h
          exact (ihb ‹_›).intOpRight op _
        · exact local_sound h
      · exact local_sound h
  | fix a iha =>
    rw [Expr.headStep] at h
    split at h
    · cases h
      exact (iha ‹_›).fixBody
    · exact local_sound h
  | choice a b iha _ =>
    rw [Expr.headStep] at h
    split at h
    · cases h
      exact (iha ‹_›).choiceLeft b
    · exact local_sound h
  | split a b c iha _ _ =>
    rw [Expr.headStep] at h
    split at h
    · cases h
      exact (iha ‹_›).splitBody b c
    · exact local_sound h
  | tupleCase a b c iha _ _ =>
    rw [Expr.headStep] at h
    split at h
    · cases h
      exact (iha ‹_›).tupleCaseBody b c
    · exact local_sound h
  | _ => simp [Expr.headStep] at h

theorem Expr.headStep_eq_some_iff {e e' : Expr} :
    e.headStep = some e' ↔ IsHeadReduction e e' :=
  ⟨Expr.headStep_sound, IsHeadReduction.headStep_eq_some⟩

end Lot
