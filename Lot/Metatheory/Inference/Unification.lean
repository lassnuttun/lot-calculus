module

public import Lot.Inference.Unification
public import Mathlib.Data.Finset.Card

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

theorem Ty.occurs_iff {α : Nat} {τ : Ty} : τ.occurs α = true ↔ α ∈ τ.vars := by
  induction τ <;> simp_all [Ty.occurs, Ty.vars]

/-! ## Soundness -/

theorem unifyStep_sound {elim : Constraints → Option TySubst}
    (helim : ∀ {C : Constraints} {s : TySubst}, elim C = some s → s.Solves C)
    {m : Nat} {C : Constraints} {s : TySubst} (h : unifyStep elim m C = some s) : s.Solves C := by
  fun_induction unifyStep elim m C generalizing s with
  | case1 =>
    cases h
    simp [TySubst.Solves]
  | case3 _ _ _ ih => exact TySubst.solves_cons.mpr ⟨rfl, ih h⟩
  | case5 _ C α τ hα _ | case7 _ C τ α _ hα _ =>
    cases hu : elim (Constraints.subst (TySubst.single α τ) C) with
    | none => simp [hu] at h
    | some s' =>
      simp only [hu] at h
      cases h
      refine TySubst.solves_cons.mpr ⟨?_, TySubst.solves_subst.mp (helim hu)⟩
      simp [Ty.subst_andThen, Ty.subst_single_of_not_mem (mt Ty.occurs_iff.mpr hα), Ty.subst,
        TySubst.andThen, TySubst.single]
  | case8 _ _ _ _ _ _ _ ih =>
    obtain ⟨h₁, h₂, hC⟩ : _ ∧ _ ∧ _ := by
      have := ih h
      rw [TySubst.solves_cons, TySubst.solves_cons] at this
      exact this
    exact TySubst.solves_cons.mpr ⟨by simp [Ty.subst, h₁, h₂], hC⟩
  | case9 _ _ _ _ _ ih | case10 _ _ _ _ _ ih =>
    obtain ⟨h₁, hC⟩ := TySubst.solves_cons.mp (ih h)
    exact TySubst.solves_cons.mpr ⟨by simp [Ty.subst, h₁], hC⟩
  | case2 | case4 | case6 | case11 => cases h

theorem unifyVars_sound {n : Nat} {C : Constraints} {s : TySubst} (h : unifyVars n C = some s) :
    s.Solves C := by
  induction n generalizing C s with
  | zero =>
    rw [unifyVars] at h
    exact unifyStep_sound (fun h' => by simp at h') h
  | succ n ih =>
    rw [unifyVars] at h
    exact unifyStep_sound ih h

-- unify C = s  ⟹  s solves C
theorem unify_sound {C : Constraints} {s : TySubst} (h : unify C = some s) : s.Solves C :=
  unifyVars_sound h

/-! ## Sizes and type variables -/

def Constraints.vars : Constraints → Finset Nat
  | [] => ∅
  | (τ₁, τ₂) :: (C : Constraints) => τ₁.vars ∪ τ₂.vars ∪ C.vars

theorem Ty.size_pos (τ : Ty) : 0 < τ.size := by
  cases τ <;> simp [Ty.size]

theorem Ty.card_vars_le_size (τ : Ty) : τ.vars.card ≤ τ.size := by
  induction τ with
  | int | unit | tvar => simp [Ty.vars, Ty.size]
  | arrow τ₁ τ₂ ih₁ ih₂ =>
    have := Finset.card_union_le τ₁.vars τ₂.vars
    simp only [Ty.vars, Ty.size]
    omega
  | list τ ih | ref τ ih =>
    simp only [Ty.vars, Ty.size]
    omega

theorem Constraints.card_vars_le_size (C : Constraints) : C.vars.card ≤ C.size := by
  induction C with
  | nil => simp [Constraints.vars, Constraints.size]
  | cons c C ih =>
    have h₁ := Finset.card_union_le (c.1.vars ∪ c.2.vars) (Constraints.vars C)
    have h₂ := Finset.card_union_le c.1.vars c.2.vars
    have h₃ := c.1.card_vars_le_size
    have h₄ := c.2.card_vars_le_size
    simp only [Constraints.vars, Constraints.size]
    omega

theorem Ty.vars_subst_single {α : Nat} {τ : Ty} (hα : α ∉ τ.vars) (τ' : Ty) :
    (τ'.subst (.single α τ)).vars ⊆ (τ'.vars ∪ τ.vars).erase α := by
  induction τ' with
  | tvar β => grind [Ty.subst, Ty.vars, TySubst.single]
  | _ => grind [Ty.subst, Ty.vars]

theorem Constraints.vars_subst_single {α : Nat} {τ : Ty} (hα : α ∉ τ.vars) (C : Constraints) :
    (C.subst (.single α τ)).vars ⊆ (C.vars ∪ τ.vars).erase α := by
  induction C with
  | nil => simp [Constraints.subst, Constraints.vars]
  | cons c C ih =>
    have h₁ := Ty.vars_subst_single hα c.1
    have h₂ := Ty.vars_subst_single hα c.2
    grind [Constraints.subst, Constraints.vars]

-- eliminating α removes it from the type variables
theorem Constraints.card_vars_subst_single_lt {α : Nat} {τ : Ty} {C C' : Constraints}
    (hα : α ∉ τ.vars) (h : C'.vars = insert α (τ.vars ∪ C.vars)) :
    (C.subst (.single α τ)).vars.card < C'.vars.card := by
  have hs := Constraints.vars_subst_single hα C
  have hC : α ∉ (C.subst (.single α τ)).vars := by grind
  have hC' : α ∈ C'.vars := by grind
  exact Finset.card_lt_card ⟨by grind, fun hsub => hC (hsub hC')⟩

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

theorem unifyStep_complete {elim : Constraints → Option TySubst} {n : Nat}
    (helim : ∀ {C : Constraints} {s' : TySubst}, C.vars.card < n → s'.Solves C →
      ∃ s, elim C = some s ∧ ∃ s'', s' = s.andThen s'')
    {m : Nat} {C : Constraints} {s' : TySubst} (hn : C.vars.card ≤ n) (hm : C.size ≤ m)
    (h : s'.Solves C) : ∃ s, unifyStep elim m C = some s ∧ ∃ s'', s' = s.andThen s'' := by
  fun_induction unifyStep elim m C generalizing s' with
  | case1 => exact ⟨_, rfl, s', (TySubst.empty_andThen s').symm⟩
  | case2 c C =>
    obtain ⟨τ₁, τ₂⟩ := c
    have := τ₁.size_pos
    simp only [Constraints.size] at hm
    omega
  | case3 _ τ _ ih =>
    have := τ.size_pos
    refine ih ((Finset.card_le_card ?_).trans hn) ?_ (TySubst.solves_cons.mp h).2
    · grind [Constraints.vars]
    · simp only [Constraints.size] at hm
      omega
  | case4 _ _ α τ hα hne =>
    exact absurd (TySubst.solves_cons.mp h).1 (Ty.subst_ne_of_occurs (Ty.occurs_iff.mp hα) hne s')
  | case6 _ _ τ α _ hα hne =>
    exact absurd (TySubst.solves_cons.mp h).1.symm
      (Ty.subst_ne_of_occurs (Ty.occurs_iff.mp hα) (fun h' => hne h'.symm) s')
  | case5 _ C α τ hα _ | case7 _ C τ α _ hα _ =>
    obtain ⟨hhead, hC⟩ := TySubst.solves_cons.mp h
    have hkey : (TySubst.single α τ).andThen s' = s' := by
      apply TySubst.single_andThen
      first | exact hhead | exact hhead.symm
    have hC' : s'.Solves (Constraints.subst (TySubst.single α τ) C) := by
      rw [TySubst.solves_subst, hkey]
      exact hC
    obtain ⟨s₀, hu, s'', hs'⟩ := helim (lt_of_lt_of_le (Constraints.card_vars_subst_single_lt
      (mt Ty.occurs_iff.mpr hα) (by grind [Constraints.vars, Ty.vars])) hn) hC'
    refine ⟨(TySubst.single α τ).andThen s₀, by simp [hu], s'', ?_⟩
    rw [TySubst.andThen_assoc, ← hs', hkey]
  | case8 _ _ _ _ _ _ _ ih =>
    obtain ⟨hhead, hC⟩ := TySubst.solves_cons.mp h
    simp only [Ty.subst, Ty.arrow.injEq] at hhead
    refine ih ((Finset.card_le_card ?_).trans hn) ?_
      (TySubst.solves_cons.mpr ⟨hhead.1, TySubst.solves_cons.mpr ⟨hhead.2, hC⟩⟩)
    · grind [Constraints.vars, Ty.vars]
    · simp only [Constraints.size, Ty.size] at hm ⊢
      omega
  | case9 _ _ _ _ _ ih | case10 _ _ _ _ _ ih =>
    obtain ⟨hhead, hC⟩ := TySubst.solves_cons.mp h
    simp only [Ty.subst, Ty.list.injEq, Ty.ref.injEq] at hhead
    refine ih ((Finset.card_le_card ?_).trans hn) ?_ (TySubst.solves_cons.mpr ⟨hhead, hC⟩)
    · grind [Constraints.vars, Ty.vars]
    · simp only [Constraints.size, Ty.size] at hm ⊢
      omega
  | case11 _ τ₁ τ₂ _ hne hv₁ hv₂ ha hl hr =>
    exfalso
    have hhead := (TySubst.solves_cons.mp h).1
    cases τ₁ <;> cases τ₂ <;> simp_all [Ty.subst]
    exact ha _ _ _ _ rfl rfl rfl rfl

theorem unifyVars_complete {n : Nat} {C : Constraints} {s' : TySubst} (hn : C.vars.card ≤ n)
    (h : s'.Solves C) : ∃ s, unifyVars n C = some s ∧ ∃ s'', s' = s.andThen s'' := by
  induction n generalizing C s' with
  | zero =>
    rw [unifyVars]
    exact unifyStep_complete (n := 0) (fun hlt => absurd hlt (Nat.not_lt_zero _)) hn le_rfl h
  | succ n ih =>
    rw [unifyVars]
    exact unifyStep_complete (fun hlt hs => ih (Nat.lt_succ_iff.mp hlt) hs) hn le_rfl h

-- s' solves C  ⟹  unify C = s and s' = s ; s''
theorem unify_complete {C : Constraints} {s' : TySubst} (h : s'.Solves C) :
    ∃ s, unify C = some s ∧ ∃ s'', s' = s.andThen s'' :=
  unifyVars_complete C.card_vars_le_size h

end Lot
