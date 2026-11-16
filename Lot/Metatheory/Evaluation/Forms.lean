module

public import Lot.Core.Forms
public import Lot.Evaluation.Forms

@[expose] public section

namespace Lot

mutual
  theorem IsSingle.isSingle {e : Expr} (h : IsSingle e) : e.isSingle = true := by
    cases h with
    | unit => rfl
    | int => rfl
    | lam => rfl
    | tuple h => exact IsTupleValue.isSingle h
  termination_by (sizeOf e, 1)
  decreasing_by
    simp_all
    exact Prod.Lex.right _ (by decide)

  theorem IsTupleValue.isSingle {e : Expr} (h : IsTupleValue e) : e.isSingle = true := by
    cases h with
    | nil => rfl
    | cons h t => simp [Expr.isSingle, h.isSingle, t.isTupleValue]
  termination_by (sizeOf e, 0)
  decreasing_by all_goals simp_all; omega

  theorem IsTupleValue.isTupleValue {e : Expr} (h : IsTupleValue e) :
      Expr.isTupleValue e = true := by
    cases h with
    | nil => rfl
    | cons h t => simp [Expr.isTupleValue, h.isSingle, t.isTupleValue]
  termination_by (sizeOf e, 0)
  decreasing_by all_goals simp_all; omega
end

private theorem booleanForms_sound (e : Expr) :
    (e.isSingle = true → IsSingle e) ∧ (e.isTupleValue = true → IsTupleValue e) := by
  induction e with
  | unit => exact ⟨fun _ => .unit, by simp [Expr.isTupleValue]⟩
  | int n => exact ⟨fun _ => .int n, by simp [Expr.isTupleValue]⟩
  | lam b _ => exact ⟨fun _ => .lam b, by simp [Expr.isTupleValue]⟩
  | nil => exact ⟨fun _ => .tuple .nil, fun _ => .nil⟩
  | cons h t ihh iht =>
    constructor
    · intro hs
      change (h.isSingle && t.isTupleValue) = true at hs
      simp only [Bool.and_eq_true] at hs
      obtain ⟨hh, ht⟩ := hs
      exact .tuple (.cons (ihh.1 hh) (iht.2 ht))
    · intro hs
      change (h.isSingle && t.isTupleValue) = true at hs
      simp only [Bool.and_eq_true] at hs
      obtain ⟨hh, ht⟩ := hs
      exact .cons (ihh.1 hh) (iht.2 ht)
  | _ => simp [Expr.isSingle, Expr.isTupleValue]

theorem Expr.isSingle_iff {e : Expr} : e.isSingle = true ↔ IsSingle e :=
  ⟨(booleanForms_sound e).1, IsSingle.isSingle⟩

theorem Expr.isTupleValue_iff {e : Expr} : e.isTupleValue = true ↔ IsTupleValue e :=
  ⟨(booleanForms_sound e).2, IsTupleValue.isTupleValue⟩

theorem IsSingle.ne_fail {e : Expr} (h : IsSingle e) : e ≠ .fail := by
  intro he
  have := h.isSingle
  simp [he, Expr.isSingle] at this

theorem IsSingle.ne_choice {e a b : Expr} (h : IsSingle e) : e ≠ .choice a b := by
  intro he
  have := h.isSingle
  simp [he, Expr.isSingle] at this

end Lot
