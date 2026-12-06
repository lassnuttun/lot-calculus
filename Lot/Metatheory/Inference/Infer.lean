module

public import Lot.Inference.Infer
public import Lot.Metatheory.Inference.Constraints

@[expose] public section

namespace Lot

-- infer e = τ  ⟹  ·, · ⊢ e : τ ⊣ none
theorem infer_sound {e : Expr} {τ : Ty} (h : infer e = some τ) : Expr.HasType [] [] e τ none := by
  simp only [infer, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.exists] at h
  obtain ⟨τ₀, C, n, hc, s, hs, rfl⟩ := h
  exact Expr.constraints_sound e hc (unify_sound hs)

-- ·, · ⊢ e : τ' ⊣ none  ⟹  infer e = τ for some τ of which τ' is an instance
theorem infer_complete {e : Expr} {τ' : Ty} (h : Expr.HasType [] [] e τ' none) :
    ∃ τ, infer e = some τ ∧ τ'.IsInstance τ := by
  obtain ⟨τ, C, n', hc, -, -, -, s, -, hs, he⟩ :=
    Expr.constraints_complete e (Γ := []) (n := 0) (s₀ := TySubst.empty) (by simp) h
  obtain ⟨s₁, hu, s'', rfl⟩ := unify_complete hs
  refine ⟨τ.subst s₁, by simp [infer, hc, hu], s'', ?_⟩
  rw [← he, Ty.subst_andThen]

-- ·, · ⊢ e : τ' ⊣ none  ⟺  τ' is an instance of the type infer e returns
theorem hasType_iff_infer {e : Expr} {τ' : Ty} :
    Expr.HasType [] [] e τ' none ↔ ∃ τ, infer e = some τ ∧ τ'.IsInstance τ := by
  refine ⟨infer_complete, ?_⟩
  rintro ⟨τ, h, s'', rfl⟩
  simp only [infer, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.exists] at h
  obtain ⟨τ₀, C, n, hc, s, hs, rfl⟩ := h
  rw [← Ty.subst_andThen]
  exact Expr.constraints_sound e hc ((unify_sound hs).andThen s'')

-- infer e fails  ⟺  e has no type
theorem infer_eq_none_iff {e : Expr} :
    infer e = none ↔ ¬ ∃ τ', Expr.HasType [] [] e τ' none := by
  constructor
  · rintro h ⟨τ', ht⟩
    obtain ⟨τ, hi, -⟩ := infer_complete ht
    rw [h] at hi
    cases hi
  · intro h
    cases hi : infer e with
    | none => rfl
    | some τ => exact absurd ⟨τ, infer_sound hi⟩ h

end Lot
