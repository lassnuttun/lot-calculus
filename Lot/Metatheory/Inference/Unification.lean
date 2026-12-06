module

public import Lot.Inference.Unification

@[expose] public section

namespace Lot

/-! ## Substitutions -/

theorem Ty.subst_andThen (s₁ s₂ : TySubst) (τ : Ty) :
    τ.subst (s₁.andThen s₂) = (τ.subst s₁).subst s₂ := by
  induction τ <;> simp_all [Ty.subst, TySubst.andThen]

theorem Ty.subst_single_of_not_mem {α : Nat} {τ : Ty} (hα : α ∉ τ.vars) (τ' : Ty) :
    τ.subst (.single α τ') = τ := by
  induction τ <;> grind [Ty.subst, Ty.vars, TySubst.single]

theorem TySubst.solves_cons {s : TySubst} {c : Constraint} {C : Constraints} :
    s.Solves (c :: C) ↔ c.1.subst s = c.2.subst s ∧ s.Solves C := by
  simp [TySubst.Solves]

theorem TySubst.solves_append {s : TySubst} {C₁ C₂ : Constraints} :
    s.Solves (C₁ ++ C₂) ↔ s.Solves C₁ ∧ s.Solves C₂ := by
  simp only [TySubst.Solves, List.mem_append]
  grind

theorem TySubst.solves_subst {s₁ s₂ : TySubst} {C : Constraints} :
    s₂.Solves (C.subst s₁) ↔ (s₁.andThen s₂).Solves C := by
  constructor
  · intro h c hc
    have := h (c.1.subst s₁, c.2.subst s₁) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    simpa [Ty.subst_andThen] using this
  · intro h c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    simpa [Ty.subst_andThen] using h c' hc'

theorem TySubst.Solves.andThen {s : TySubst} {C : Constraints} (h : s.Solves C) (s' : TySubst) :
    (s.andThen s').Solves C :=
  fun c hc => by rw [Ty.subst_andThen, Ty.subst_andThen, h c hc]

/-! ## Soundness -/

-- unify C = s  ⟹  s solves C
theorem unify_sound {C : Constraints} {s : TySubst} (h : unify C = some s) : s.Solves C := by
  fun_induction unify C generalizing s with
  | case1 =>
    cases h
    simp [TySubst.Solves]
  | case2 _ _ ih => exact TySubst.solves_cons.mpr ⟨rfl, ih h⟩
  | case4 C α τ hα _ ih | case6 C τ α _ hα _ ih =>
    cases hu : unify (Constraints.subst (TySubst.single α τ) C) with
    | none => simp [hu] at h
    | some s' =>
      simp only [hu] at h
      cases h
      refine TySubst.solves_cons.mpr ⟨?_, TySubst.solves_subst.mp (ih hu)⟩
      simp [Ty.subst_andThen, Ty.subst_single_of_not_mem hα, Ty.subst, TySubst.andThen,
        TySubst.single]
  | case7 _ _ _ _ _ _ ih =>
    obtain ⟨h₁, h₂, hC⟩ : _ ∧ _ ∧ _ := by
      have := ih h
      rw [TySubst.solves_cons, TySubst.solves_cons] at this
      exact this
    exact TySubst.solves_cons.mpr ⟨by simp [Ty.subst, h₁, h₂], hC⟩
  | case8 _ _ _ _ ih | case9 _ _ _ _ ih =>
    obtain ⟨h₁, hC⟩ := TySubst.solves_cons.mp (ih h)
    exact TySubst.solves_cons.mpr ⟨by simp [Ty.subst, h₁], hC⟩
  | case3 | case5 | case10 => cases h

/-! ## Completeness -/

theorem TySubst.empty_andThen (s : TySubst) : TySubst.empty.andThen s = s := by
  funext α
  rfl

theorem TySubst.andThen_assoc (s₁ s₂ s₃ : TySubst) :
    (s₁.andThen s₂).andThen s₃ = s₁.andThen (s₂.andThen s₃) := by
  funext α
  simp [TySubst.andThen, Ty.subst_andThen]

theorem Ty.size_le_subst {α : Nat} {τ : Ty} (s : TySubst) (h : α ∈ τ.vars) :
    (s α).size ≤ (τ.subst s).size := by
  induction τ with
  | tvar β =>
    simp only [Ty.vars, Finset.mem_singleton] at h
    subst h
    exact le_refl _
  | int | unit => simp [Ty.vars] at h
  | arrow τ₁ τ₂ ih₁ ih₂ =>
    simp only [Ty.vars, Finset.mem_union] at h
    simp only [Ty.subst, Ty.size]
    rcases h with h | h
    · have := ih₁ h; omega
    · have := ih₂ h; omega
  | list τ ih | ref τ ih =>
    simp only [Ty.vars] at h
    simp only [Ty.subst, Ty.size]
    have := ih h; omega

-- occurs check: α occurs properly in τ  ⟹  no substitution unifies α and τ
theorem Ty.subst_ne_of_occurs {α : Nat} {τ : Ty} (h : α ∈ τ.vars) (hne : Ty.tvar α ≠ τ)
    (s : TySubst) : s α ≠ τ.subst s := by
  intro heq
  have hlt : (s α).size < (τ.subst s).size := by
    cases τ with
    | tvar β =>
      simp only [Ty.vars, Finset.mem_singleton] at h
      exact absurd (congrArg Ty.tvar h) hne
    | int | unit => simp [Ty.vars] at h
    | arrow τ₁ τ₂ =>
      simp only [Ty.vars, Finset.mem_union] at h
      simp only [Ty.subst, Ty.size]
      rcases h with h | h
      · have := Ty.size_le_subst s h; omega
      · have := Ty.size_le_subst s h; omega
    | list τ | ref τ =>
      simp only [Ty.vars] at h
      simp only [Ty.subst, Ty.size]
      have := Ty.size_le_subst s h; omega
  rw [heq] at hlt
  exact lt_irrefl _ hlt

-- s α = τ s  ⟹  (α ↦ τ) ; s = s
theorem TySubst.single_andThen {α : Nat} {τ : Ty} {s : TySubst} (h : s α = τ.subst s) :
    (TySubst.single α τ).andThen s = s := by
  funext β
  by_cases hβ : β = α
  · subst hβ
    simp [TySubst.andThen, TySubst.single, h]
  · simp [TySubst.andThen, TySubst.single, hβ, Ty.subst]

-- s' solves C  ⟹  unify C = s and s' = s ; s''
theorem unify_complete {C : Constraints} {s' : TySubst} (h : s'.Solves C) :
    ∃ s, unify C = some s ∧ ∃ s'', s' = s.andThen s'' := by
  fun_induction unify C generalizing s' with
  | case1 => exact ⟨_, rfl, s', (TySubst.empty_andThen s').symm⟩
  | case2 _ _ ih => exact ih (TySubst.solves_cons.mp h).2
  | case3 _ α τ hα hne =>
    exact absurd (TySubst.solves_cons.mp h).1 (Ty.subst_ne_of_occurs hα hne s')
  | case5 _ τ α _ hα hne =>
    exact absurd (TySubst.solves_cons.mp h).1.symm
      (Ty.subst_ne_of_occurs hα (fun h' => hne h'.symm) s')
  | case4 C α τ hα _ ih | case6 C τ α _ hα _ ih =>
    obtain ⟨hhead, hC⟩ := TySubst.solves_cons.mp h
    have hkey : (TySubst.single α τ).andThen s' = s' := by
      apply TySubst.single_andThen
      first | exact hhead | exact hhead.symm
    have hC' : s'.Solves (Constraints.subst (TySubst.single α τ) C) := by
      rw [TySubst.solves_subst, hkey]
      exact hC
    obtain ⟨s₀, hu, s'', hs'⟩ := ih hC'
    refine ⟨(TySubst.single α τ).andThen s₀, by simp [hu], s'', ?_⟩
    rw [TySubst.andThen_assoc, ← hs', hkey]
  | case7 _ _ _ _ _ _ ih =>
    obtain ⟨hhead, hC⟩ := TySubst.solves_cons.mp h
    simp only [Ty.subst, Ty.arrow.injEq] at hhead
    exact ih (TySubst.solves_cons.mpr ⟨hhead.1, TySubst.solves_cons.mpr ⟨hhead.2, hC⟩⟩)
  | case8 _ _ _ _ ih | case9 _ _ _ _ ih =>
    obtain ⟨hhead, hC⟩ := TySubst.solves_cons.mp h
    simp only [Ty.subst, Ty.list.injEq, Ty.ref.injEq] at hhead
    exact ih (TySubst.solves_cons.mpr ⟨hhead, hC⟩)
  | case10 τ₁ τ₂ _ hne hv₁ hv₂ ha hl hr =>
    exfalso
    have hhead := (TySubst.solves_cons.mp h).1
    cases τ₁ <;> cases τ₂ <;> simp_all [Ty.subst]
    exact ha _ _ _ _ rfl rfl rfl rfl

end Lot
