module

public import Lot.Evaluation.Step

@[expose] public section

namespace Lot

theorem Expr.localStep_sound {e e' : Expr} (h : e.localStep = some e') :
    IsLocalReduction e e' := by
  unfold Expr.localStep at h
  split at h <;> first | (cases h; constructor) | contradiction

theorem IsLocalReduction.localStep_eq_some {e e' : Expr} (h : IsLocalReduction e e') :
    e.localStep = some e' := by
  cases h <;> rfl

theorem Expr.localStep_eq_some_iff {e e' : Expr} :
    e.localStep = some e' ↔ IsLocalReduction e e' :=
  ⟨Expr.localStep_sound, IsLocalReduction.localStep_eq_some⟩

theorem IsHeadForm.localStep_eq_none {e : Expr} (h : IsHeadForm e) :
    e.localStep = none := by
  cases h <;> rfl

end Lot
