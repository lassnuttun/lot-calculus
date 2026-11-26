module

public import Lot.Metatheory.Evaluation.Local
public import Lot.Metatheory.Congruence

@[expose] public section

namespace Lot

mutual
  theorem IsSingle.headStep_eq_none {e : Expr} (h : IsSingle e) : e.headStep = none := by
    cases h with
    | unit => rfl
    | int => rfl
    | lam => rfl
    | tuple h => exact h.headStep_eq_none
  termination_by (sizeOf e, 1)
  decreasing_by
    simp_all
    exact Prod.Lex.right _ (by decide)

  theorem IsTupleValue.headStep_eq_none {e : Expr} (h : IsTupleValue e) :
      e.headStep = none := by
    cases h with
    | nil => rfl
    | cons h t =>
      simp only [Expr.headStep, h.headStep_eq_none, h.isSingle, ↓reduceIte,
        t.headStep_eq_none]
      exact (IsSingle.tuple (.cons h t)).localStep_eq_none
  termination_by (sizeOf e, 0)
  decreasing_by all_goals simp_all; omega
end

theorem IsHeadForm.headStep_eq_none {e : Expr} (h : IsHeadForm e) :
    e.headStep = none := by
  cases h with
  | fail => rfl
  | single h => exact h.headStep_eq_none
  | choice tail h =>
    rw [Expr.headStep, h.headStep_eq_none]
    exact (IsHeadForm.choice tail h).localStep_eq_none

theorem IsLocalReduction.headStep_eq_localStep {e e' : Expr} (h : IsLocalReduction e e') :
    e.headStep = e.localStep := by
  have single_head (v : Single) := v.property.headStep_eq_none
  have single_bool (v : Single) := v.property.isSingle
  have tuple_head (t : TupleValue) := t.property.headStep_eq_none
  have tuple_bool (t : TupleValue) := t.property.isSingle
  have choice_head (v : Single) (t : Expr) := (IsHeadForm.choice t v.property).headStep_eq_none
  have cons_head (h : Single) (t : TupleValue) :=
    (IsTupleValue.cons h.property t.property).headStep_eq_none
  have cons_bool (h : Single) (t : TupleValue) :=
    (IsTupleValue.cons h.property t.property).isSingle
  cases h <;> rw [Expr.headStep]
  all_goals try simp only [single_head, single_bool, tuple_head, tuple_bool, choice_head,
      cons_head, cons_bool, ↓reduceIte]
  all_goals rfl

theorem IsLocalReduction.headStep_eq_some {e e' : Expr} (h : IsLocalReduction e e') :
    e.headStep = some e' :=
  h.headStep_eq_localStep.trans (Expr.localStep_eq_some_iff.mpr h)

theorem HeadCtx.headStep_plug {e e' : Expr} (H : HeadCtx)
    (h : e.headStep = some e') : (H.plug e).headStep = some (H.plug e') := by
  induction H with
  | hole => exact h
  | _ =>
    simp_all [HeadCtx.plug, Expr.headStep, IsSingle.headStep_eq_none,
      IsSingle.isSingle]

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
    rw [Expr.headStep] at h
    split at h
    · cases h
      exact (iha ‹_›).appLeft b
    · split at h
      · split at h
        · cases h
          exact (ihb ‹_›).appRight a (Expr.isSingle_iff.mp ‹_›)
        · exact local_sound h
      · exact local_sound h
  | index a b iha ihb =>
    rw [Expr.headStep] at h
    split at h
    · cases h
      exact (iha ‹_›).indexLeft b
    · split at h
      · split at h
        · cases h
          exact (ihb ‹_›).indexRight a (Expr.isSingle_iff.mp ‹_›)
        · exact local_sound h
      · exact local_sound h
  | cons a b iha ihb =>
    rw [Expr.headStep] at h
    split at h
    · cases h
      exact (iha ‹_›).consLeft b
    · split at h
      · split at h
        · cases h
          exact (ihb ‹_›).consRight a (Expr.isSingle_iff.mp ‹_›)
        · exact local_sound h
      · exact local_sound h
  | intOp op a b iha ihb =>
    rw [Expr.headStep] at h
    split at h
    · cases h
      exact (iha ‹_›).intOpLeft op b
    · split at h
      · split at h
        · cases h
          exact (ihb ‹_›).intOpRight op a (Expr.isSingle_iff.mp ‹_›)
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
