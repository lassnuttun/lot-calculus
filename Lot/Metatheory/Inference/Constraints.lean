module

public import Lot.Typing.Rules
public import Lot.Metatheory.Induction
public import Lot.Metatheory.Inference.Freshness

@[expose] public section

namespace Lot

/-! ## Soundness -/

local macro "unfold_constraints" h:ident : tactic => `(tactic|
  simp only [Expr.constraints, Value.constraints, Tuple.constraints, bind,
    Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq, Prod.exists,
    reduceCtorEq, false_and, exists_false] at $h:ident)

local macro "split_solves" h:ident : tactic => `(tactic|
  simp only [TySubst.solves_cons, TySubst.solves_append] at $h:ident)

-- e generates τ and C  and  s solves C  ⟹  Γ s, Σ ⊢ e : τ s ⊣ none
theorem Expr.constraints_sound (e : Expr) :
    ∀ {Γ : TyCtx} {n n' : Nat} {τ : Ty} {C : Constraints} {s : TySubst} {S : StoreTy},
      e.constraints Γ n = some (τ, C, n') → s.Solves C →
        Expr.HasType (Γ.map (Ty.subst s)) S e (τ.subst s) none := by
  induction e with
  | unit =>
    intro Γ n n' τ C s S h _
    unfold_constraints h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .unit
  | int k =>
    intro Γ n n' τ C s S h _
    unfold_constraints h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .int k
  | lam b ih =>
    intro Γ n n' τ C s S h hs
    unfold_constraints h
    obtain ⟨τ₁, C₁, n₁, h₁, rfl, rfl, rfl⟩ := h
    exact .lam (ih h₁ hs)
  | tupleNil =>
    intro Γ n n' τ C s S h _
    unfold_constraints h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .nil
  | tupleCons v t ihv iht =>
    intro Γ n n' τ C s S h hs
    unfold_constraints h
    obtain ⟨τ₁, C₁, n₁, h₁, τ₂, C₂, n₂, h₂, rfl, rfl, rfl⟩ := h
    split_solves hs
    obtain ⟨hc, hs₁, hs₂⟩ := hs
    have ht := iht (S := S) h₂ hs₂
    rw [hc] at ht
    exact .tuple (ihv h₁ hs₁) ht
  | loc ℓ =>
    intro Γ n n' τ C s S h _
    unfold_constraints h
  | var x =>
    intro Γ n n' τ C s S h _
    unfold_constraints h
    obtain ⟨τ₁, hx, rfl, rfl, rfl⟩ := h
    exact .var (by simp [hx])
  | app a b iha ihb =>
    intro Γ n n' τ C s S h hs
    unfold_constraints h
    obtain ⟨τ₁, C₁, n₁, h₁, τ₂, C₂, n₂, h₂, rfl, rfl, rfl⟩ := h
    split_solves hs
    obtain ⟨hc, hs₁, hs₂⟩ := hs
    have ha := iha (S := S) h₁ hs₁
    rw [hc] at ha
    exact .appLeft ha (ihb h₂ hs₂)
  | fix a ih =>
    intro Γ n n' τ C s S h hs
    unfold_constraints h
    obtain ⟨τ₁, C₁, n₁, h₁, rfl, rfl, rfl⟩ := h
    split_solves hs
    obtain ⟨hc, hs₁⟩ := hs
    have ha := ih (S := S) h₁ hs₁
    rw [hc] at ha
    exact .fix ha
  | intOp op a b iha ihb =>
    intro Γ n n' τ C s S h hs
    unfold_constraints h
    obtain ⟨τ₁, C₁, n₁, h₁, τ₂, C₂, n₂, h₂, rfl, rfl, rfl⟩ := h
    split_solves hs
    obtain ⟨hc₁, hc₂, hs₁, hs₂⟩ := hs
    have ha := iha (S := S) h₁ hs₁
    have hb := ihb (S := S) h₂ hs₂
    rw [hc₁] at ha
    rw [hc₂] at hb
    exact .intOpLeft ha hb
  | index a b iha ihb =>
    intro Γ n n' τ C s S h hs
    unfold_constraints h
    obtain ⟨τ₁, C₁, n₁, h₁, τ₂, C₂, n₂, h₂, rfl, rfl, rfl⟩ := h
    split_solves hs
    obtain ⟨hc₁, hc₂, hs₁, hs₂⟩ := hs
    have ha := iha (S := S) h₁ hs₁
    have hb := ihb (S := S) h₂ hs₂
    rw [hc₁] at ha
    rw [hc₂] at hb
    exact .indexLeft ha hb
  | fail =>
    intro Γ n n' τ C s S h _
    unfold_constraints h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .fail
  | choice a b iha ihb =>
    intro Γ n n' τ C s S h hs
    unfold_constraints h
    obtain ⟨τ₁, C₁, n₁, h₁, τ₂, C₂, n₂, h₂, rfl, rfl, rfl⟩ := h
    split_solves hs
    obtain ⟨hc, hs₁, hs₂⟩ := hs
    have hb := ihb (S := S) h₂ hs₂
    rw [← hc] at hb
    exact .choice (iha h₁ hs₁) hb
  | split a f g iha ihf ihg =>
    intro Γ n n' τ C s S h hs
    unfold_constraints h
    obtain ⟨τ₁, C₁, n₁, h₁, τ₂, C₂, n₂, h₂, τ₃, C₃, n₃, h₃, rfl, rfl, rfl⟩ := h
    split_solves hs
    obtain ⟨hc₂, hc₃, ⟨hs₁, hs₂⟩, hs₃⟩ := hs
    have hf := ihf (S := S) h₂ hs₂
    have hg := ihg (S := S) h₃ hs₃
    rw [hc₂] at hf
    rw [hc₃] at hg
    exact .split (iha h₁ hs₁) hf hg
  | cons a b iha ihb =>
    intro Γ n n' τ C s S h hs
    unfold_constraints h
    obtain ⟨τ₁, C₁, n₁, h₁, τ₂, C₂, n₂, h₂, rfl, rfl, rfl⟩ := h
    split_solves hs
    obtain ⟨hc, hs₁, hs₂⟩ := hs
    have hb := ihb (S := S) h₂ hs₂
    rw [hc] at hb
    exact .consLeft (iha h₁ hs₁) hb
  | ref a ih =>
    intro Γ n n' τ C s S h hs
    unfold_constraints h
    obtain ⟨τ₁, C₁, n₁, h₁, rfl, rfl, rfl⟩ := h
    exact .ref (ih h₁ hs)
  | deref a ih =>
    intro Γ n n' τ C s S h hs
    unfold_constraints h
    obtain ⟨τ₁, C₁, n₁, h₁, rfl, rfl, rfl⟩ := h
    split_solves hs
    obtain ⟨hc, hs₁⟩ := hs
    have ha := ih (S := S) h₁ hs₁
    rw [hc] at ha
    exact .deref ha
  | assign a b iha ihb =>
    intro Γ n n' τ C s S h hs
    unfold_constraints h
    obtain ⟨τ₁, C₁, n₁, h₁, τ₂, C₂, n₂, h₂, rfl, rfl, rfl⟩ := h
    split_solves hs
    obtain ⟨hc, hs₁, hs₂⟩ := hs
    have ha := iha (S := S) h₁ hs₁
    rw [hc] at ha
    exact .assignLeft ha (ihb h₂ hs₂)
  | choiceSaved =>
    intro Γ n n' τ C s S h _
    unfold_constraints h
  | splitSaved =>
    intro Γ n n' τ C s S h _
    unfold_constraints h

/-! ## Completeness -/

-- What e₁'s constraints still satisfy after e₂ has been processed with fresh variables.
theorem Expr.constraints_chain {n n₁ : Nat} {s₀ s₁ s₂ : TySubst} {τ₁ : Ty} {C₁ : Constraints}
    (hn₁ : n ≤ n₁) (hτ₁ : Ty.Below n₁ τ₁) (hC₁ : Constraints.Below n₁ C₁)
    (ha₁ : TySubst.AgreeBelow n s₀ s₁) (hs₁ : s₁.Solves C₁) (ha₂ : TySubst.AgreeBelow n₁ s₁ s₂) :
    TySubst.AgreeBelow n s₀ s₂ ∧ s₂.Solves C₁ ∧ τ₁.subst s₂ = τ₁.subst s₁ :=
  ⟨ha₁.trans (ha₂.mono hn₁), hs₁.congr ha₂ hC₁, (Ty.subst_congr ha₂ hτ₁).symm⟩

local macro "below_tac" : tactic => `(tactic| (
  simp only [Constraints.below_cons, Constraints.below_append, Ty.below_arrow, Ty.below_tvar,
    Ty.below_list, Ty.below_ref, Ty.below_int, Ty.below_unit, and_true, true_and]
  repeat' apply And.intro
  all_goals first
    | omega
    | (apply Ty.Below.mono <;> first | assumption | omega)
    | (apply Constraints.Below.mono <;> first | assumption | omega)))

local macro "constraints_eq" : tactic => `(tactic|
  simp [Expr.constraints, Value.constraints, Tuple.constraints, *])

-- ·Γ s₀, · ⊢ e : τ' ⊣ none  ⟹  e generates τ and C, and some s ⊇ s₀ solves C with τ s = τ'
theorem Expr.constraints_complete (e : Expr) :
    ∀ {Γ : TyCtx} {n : Nat} {s₀ : TySubst} {τ' : Ty},
      (∀ τ ∈ Γ, Ty.Below n τ) →
      Expr.HasType (Γ.map (Ty.subst s₀)) [] e τ' none →
      ∃ τ C n', e.constraints Γ n = some (τ, C, n') ∧ n ≤ n' ∧ Ty.Below n' τ ∧
        Constraints.Below n' C ∧
        ∃ s, TySubst.AgreeBelow n s₀ s ∧ s.Solves C ∧ τ.subst s = τ' := by
  induction e with
  | unit =>
    intro Γ n s₀ τ' _ h
    cases h
    exact ⟨_, [], n, rfl, le_refl _, by simp, by simp, s₀, .refl _ _, (fun _ h => nomatch h), rfl⟩
  | int k =>
    intro Γ n s₀ τ' _ h
    cases h
    exact ⟨_, [], n, rfl, le_refl _, by simp, by simp, s₀, .refl _ _, (fun _ h => nomatch h), rfl⟩
  | tupleNil =>
    intro Γ n s₀ τ' _ h
    obtain ⟨τ'', rfl⟩ : ∃ τ'', τ' = .list τ'' := by
      cases h
      exact ⟨_, rfl⟩
    refine ⟨.list (.tvar n), [], n + 1, rfl, by omega, by simp, by simp,
      s₀.update n τ'', TySubst.agreeBelow_update s₀ (le_refl _) τ'', (fun _ h => nomatch h), ?_⟩
    simp [Ty.subst, TySubst.update]
  | loc ℓ =>
    intro Γ n s₀ τ' _ h
    cases h with
    | loc hℓ => simp at hℓ
  | var x =>
    intro Γ n s₀ τ' hΓ h
    cases h with
    | var hx =>
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hx
      obtain ⟨τ, hx, rfl⟩ := hx
      exact ⟨τ, [], n, by constraints_eq, le_refl _, hΓ τ (List.mem_of_getElem? hx), by simp,
        s₀, .refl _ _, (fun _ h => nomatch h), rfl⟩
  | fail =>
    intro Γ n s₀ τ' _ h
    cases h
    refine ⟨.tvar n, [], n + 1, rfl, by omega, by simp, by simp,
      s₀.update n τ', TySubst.agreeBelow_update s₀ (le_refl _) τ', (fun _ h => nomatch h), ?_⟩
    simp [Ty.subst, TySubst.update]
  | lam b ih =>
    intro Γ n s₀ τ' hΓ h
    obtain ⟨τ₁', τ₂', rfl, hb⟩ : ∃ τ₁' τ₂', τ' = .arrow τ₁' τ₂' ∧
        Expr.HasType (τ₁' :: Γ.map (Ty.subst s₀)) [] b τ₂' none := by
      cases h with
      | lam hb => exact ⟨_, _, rfl, hb⟩
    have hΓ' : ∀ τ ∈ Ty.tvar n :: Γ, Ty.Below (n + 1) τ := by
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · simp
      · exact (hΓ τ hτ).mono (by omega)
    have hmap : (Ty.tvar n :: Γ).map (Ty.subst (s₀.update n τ₁')) = τ₁' :: Γ.map (Ty.subst s₀) := by
      rw [List.map_cons, ← TyCtx.map_congr (TySubst.agreeBelow_update s₀ (le_refl n) τ₁') hΓ]
      simp [Ty.subst, TySubst.update]
    rw [← hmap] at hb
    obtain ⟨τ₂, C, n', hc, hn', hτ₂, hC, s, ha, hs, he⟩ := ih hΓ' hb
    refine ⟨.arrow (.tvar n) τ₂, C, n', by constraints_eq, by omega,
      Ty.below_arrow.mpr ⟨Ty.below_tvar.mpr (by omega), hτ₂⟩, hC, s, ?_, hs, ?_⟩
    · exact (TySubst.agreeBelow_update s₀ (le_refl n) τ₁').trans (ha.mono (by omega))
    · have hsn := ha n (by omega)
      simp only [TySubst.update, ite_true] at hsn
      simp [Ty.subst, ← hsn, he]
  | tupleCons v t ihv iht =>
    intro Γ n s₀ τ' hΓ h
    cases h with
    | tuple hv ht =>
      obtain ⟨τ₁, C₁, n₁, hc₁, hn₁, hτ₁, hC₁, s₁, ha₁, hs₁, he₁⟩ := ihv hΓ hv
      rw [TyCtx.map_congr ha₁ hΓ] at ht
      obtain ⟨τ₂, C₂, n₂, hc₂, hn₂, hτ₂, hC₂, s₂, ha₂, hs₂, he₂⟩ :=
        iht (fun τ hτ => (hΓ τ hτ).mono hn₁) ht
      obtain ⟨ha, hs₁', he₁'⟩ := Expr.constraints_chain hn₁ hτ₁ hC₁ ha₁ hs₁ ha₂
      simp only [Expr.constraints, Value.constraints] at hc₁ hc₂
      refine ⟨.list τ₁, (τ₂, .list τ₁) :: (C₁ ++ C₂), n₂, by constraints_eq, by omega,
        Ty.below_list.mpr (hτ₁.mono hn₂), ?_, s₂, ha, ?_, ?_⟩
      · simp only [Constraints.below_cons, Constraints.below_append, Ty.below_list]
        exact ⟨hτ₂, hτ₁.mono hn₂, hC₁.mono hn₂, hC₂⟩
      · refine TySubst.solves_cons.mpr ⟨?_, TySubst.solves_append.mpr ⟨hs₁', hs₂⟩⟩
        simp [Ty.subst, he₁', he₁, he₂]
      · simp [Ty.subst, he₁', he₁]
  | app a b iha ihb =>
    intro Γ n s₀ τ' hΓ h
    obtain ⟨τ₁', ha, hb⟩ : ∃ τ₁', Expr.HasType (Γ.map (Ty.subst s₀)) [] a (.arrow τ₁' τ') none ∧
        Expr.HasType (Γ.map (Ty.subst s₀)) [] b τ₁' none := by
      cases h with
      | appLeft ha hb | appRight ha hb => exact ⟨_, ha, hb⟩
    obtain ⟨τ₁, C₁, n₁, hc₁, hn₁, hτ₁, hC₁, s₁, ha₁, hs₁, he₁⟩ := iha hΓ ha
    rw [TyCtx.map_congr ha₁ hΓ] at hb
    obtain ⟨τ₂, C₂, n₂, hc₂, hn₂, hτ₂, hC₂, s₂, ha₂, hs₂, he₂⟩ :=
      ihb (fun τ hτ => (hΓ τ hτ).mono hn₁) hb
    obtain ⟨ha, hs₁', he₁'⟩ := Expr.constraints_chain hn₁ hτ₁ hC₁ ha₁ hs₁ ha₂
    have hu := TySubst.agreeBelow_update s₂ (le_refl n₂) τ'
    refine ⟨.tvar n₂, (τ₁, .arrow τ₂ (.tvar n₂)) :: (C₁ ++ C₂), n₂ + 1, by constraints_eq,
      by omega, by simp, by below_tac, s₂.update n₂ τ', ha.trans (hu.mono (by omega)), ?_,
      by simp [Ty.subst, TySubst.update]⟩
    refine TySubst.solves_cons.mpr ⟨?_, TySubst.solves_append.mpr
      ⟨hs₁'.congr hu (hC₁.mono hn₂), hs₂.congr hu hC₂⟩⟩
    simp only [Ty.subst]
    rw [← Ty.subst_congr hu (hτ₁.mono hn₂), ← Ty.subst_congr hu hτ₂, he₁', he₁, he₂]
    simp [TySubst.update]
  | fix a ih =>
    intro Γ n s₀ τ' hΓ h
    obtain ⟨ha⟩ : Expr.HasType (Γ.map (Ty.subst s₀)) [] a (.arrow τ' τ') none ∧ True := by
      cases h with
      | fix ha => exact ⟨ha, trivial⟩
    obtain ⟨τ₁, C₁, n₁, hc₁, hn₁, hτ₁, hC₁, s₁, ha₁, hs₁, he₁⟩ := ih hΓ ha
    have hu := TySubst.agreeBelow_update s₁ (le_refl n₁) τ'
    refine ⟨.tvar n₁, (τ₁, .arrow (.tvar n₁) (.tvar n₁)) :: C₁, n₁ + 1, by constraints_eq,
      by omega, by simp, by below_tac, s₁.update n₁ τ', ha₁.trans (hu.mono hn₁), ?_,
      by simp [Ty.subst, TySubst.update]⟩
    refine TySubst.solves_cons.mpr ⟨?_, hs₁.congr hu hC₁⟩
    simp only [Ty.subst]
    rw [← Ty.subst_congr hu hτ₁, he₁]
    simp [TySubst.update]
  | intOp op a b iha ihb =>
    intro Γ n s₀ τ' hΓ h
    obtain ⟨rfl, ha, hb⟩ : τ' = .int ∧ Expr.HasType (Γ.map (Ty.subst s₀)) [] a .int none ∧
        Expr.HasType (Γ.map (Ty.subst s₀)) [] b .int none := by
      cases h with
      | intOpLeft ha hb | intOpRight ha hb => exact ⟨rfl, ha, hb⟩
    obtain ⟨τ₁, C₁, n₁, hc₁, hn₁, hτ₁, hC₁, s₁, ha₁, hs₁, he₁⟩ := iha hΓ ha
    rw [TyCtx.map_congr ha₁ hΓ] at hb
    obtain ⟨τ₂, C₂, n₂, hc₂, hn₂, hτ₂, hC₂, s₂, ha₂, hs₂, he₂⟩ :=
      ihb (fun τ hτ => (hΓ τ hτ).mono hn₁) hb
    obtain ⟨ha, hs₁', he₁'⟩ := Expr.constraints_chain hn₁ hτ₁ hC₁ ha₁ hs₁ ha₂
    refine ⟨.int, (τ₁, .int) :: (τ₂, .int) :: (C₁ ++ C₂), n₂, by constraints_eq, by omega,
      by simp, by below_tac, s₂, ha, ?_, rfl⟩
    exact TySubst.solves_cons.mpr ⟨by rw [he₁', he₁]; rfl, TySubst.solves_cons.mpr
      ⟨by rw [he₂]; rfl, TySubst.solves_append.mpr ⟨hs₁', hs₂⟩⟩⟩
  | index a b iha ihb =>
    intro Γ n s₀ τ' hΓ h
    obtain ⟨ha, hb⟩ : Expr.HasType (Γ.map (Ty.subst s₀)) [] a (.list τ') none ∧
        Expr.HasType (Γ.map (Ty.subst s₀)) [] b .int none := by
      cases h with
      | indexLeft ha hb | indexRight ha hb => exact ⟨ha, hb⟩
    obtain ⟨τ₁, C₁, n₁, hc₁, hn₁, hτ₁, hC₁, s₁, ha₁, hs₁, he₁⟩ := iha hΓ ha
    rw [TyCtx.map_congr ha₁ hΓ] at hb
    obtain ⟨τ₂, C₂, n₂, hc₂, hn₂, hτ₂, hC₂, s₂, ha₂, hs₂, he₂⟩ :=
      ihb (fun τ hτ => (hΓ τ hτ).mono hn₁) hb
    obtain ⟨ha, hs₁', he₁'⟩ := Expr.constraints_chain hn₁ hτ₁ hC₁ ha₁ hs₁ ha₂
    have hu := TySubst.agreeBelow_update s₂ (le_refl n₂) τ'
    refine ⟨.tvar n₂, (τ₁, .list (.tvar n₂)) :: (τ₂, .int) :: (C₁ ++ C₂), n₂ + 1,
      by constraints_eq, by omega, by simp, by below_tac, s₂.update n₂ τ',
      ha.trans (hu.mono (by omega)), ?_, by simp [Ty.subst, TySubst.update]⟩
    refine TySubst.solves_cons.mpr ⟨?_, TySubst.solves_cons.mpr ⟨?_, TySubst.solves_append.mpr
      ⟨hs₁'.congr hu (hC₁.mono hn₂), hs₂.congr hu hC₂⟩⟩⟩
    · simp only [Ty.subst]
      rw [← Ty.subst_congr hu (hτ₁.mono hn₂), he₁', he₁]
      simp [TySubst.update]
    · rw [← Ty.subst_congr hu hτ₂, he₂]
      rfl
  | choice a b iha ihb =>
    intro Γ n s₀ τ' hΓ h
    obtain ⟨ha, hb⟩ : Expr.HasType (Γ.map (Ty.subst s₀)) [] a τ' none ∧
        Expr.HasType (Γ.map (Ty.subst s₀)) [] b τ' none := by
      cases h with
      | choice ha hb => exact ⟨ha, hb⟩
    obtain ⟨τ₁, C₁, n₁, hc₁, hn₁, hτ₁, hC₁, s₁, ha₁, hs₁, he₁⟩ := iha hΓ ha
    rw [TyCtx.map_congr ha₁ hΓ] at hb
    obtain ⟨τ₂, C₂, n₂, hc₂, hn₂, hτ₂, hC₂, s₂, ha₂, hs₂, he₂⟩ :=
      ihb (fun τ hτ => (hΓ τ hτ).mono hn₁) hb
    obtain ⟨ha, hs₁', he₁'⟩ := Expr.constraints_chain hn₁ hτ₁ hC₁ ha₁ hs₁ ha₂
    refine ⟨τ₁, (τ₁, τ₂) :: (C₁ ++ C₂), n₂, by constraints_eq, by omega, hτ₁.mono hn₂,
      by below_tac, s₂, ha, ?_, by rw [he₁', he₁]⟩
    exact TySubst.solves_cons.mpr ⟨by rw [he₁', he₁, he₂], TySubst.solves_append.mpr ⟨hs₁', hs₂⟩⟩
  | cons a b iha ihb =>
    intro Γ n s₀ τ' hΓ h
    obtain ⟨τ'', rfl, ha, hb⟩ : ∃ τ'', τ' = .list τ'' ∧
        Expr.HasType (Γ.map (Ty.subst s₀)) [] a τ'' none ∧
        Expr.HasType (Γ.map (Ty.subst s₀)) [] b (.list τ'') none := by
      cases h with
      | consLeft ha hb | consRight ha hb => exact ⟨_, rfl, ha, hb⟩
    obtain ⟨τ₁, C₁, n₁, hc₁, hn₁, hτ₁, hC₁, s₁, ha₁, hs₁, he₁⟩ := iha hΓ ha
    rw [TyCtx.map_congr ha₁ hΓ] at hb
    obtain ⟨τ₂, C₂, n₂, hc₂, hn₂, hτ₂, hC₂, s₂, ha₂, hs₂, he₂⟩ :=
      ihb (fun τ hτ => (hΓ τ hτ).mono hn₁) hb
    obtain ⟨ha, hs₁', he₁'⟩ := Expr.constraints_chain hn₁ hτ₁ hC₁ ha₁ hs₁ ha₂
    refine ⟨.list τ₁, (τ₂, .list τ₁) :: (C₁ ++ C₂), n₂, by constraints_eq, by omega,
      by below_tac, by below_tac, s₂, ha, ?_, by simp [Ty.subst, he₁', he₁]⟩
    exact TySubst.solves_cons.mpr ⟨by simp [Ty.subst, he₁', he₁, he₂],
      TySubst.solves_append.mpr ⟨hs₁', hs₂⟩⟩
  | ref a ih =>
    intro Γ n s₀ τ' hΓ h
    obtain ⟨τ'', rfl, ha⟩ : ∃ τ'', τ' = .ref τ'' ∧
        Expr.HasType (Γ.map (Ty.subst s₀)) [] a τ'' none := by
      cases h with
      | ref ha => exact ⟨_, rfl, ha⟩
    obtain ⟨τ₁, C₁, n₁, hc₁, hn₁, hτ₁, hC₁, s₁, ha₁, hs₁, he₁⟩ := ih hΓ ha
    exact ⟨.ref τ₁, C₁, n₁, by constraints_eq, hn₁, by simpa using hτ₁, hC₁, s₁, ha₁, hs₁,
      by simp [Ty.subst, he₁]⟩
  | deref a ih =>
    intro Γ n s₀ τ' hΓ h
    obtain ⟨ha⟩ : Expr.HasType (Γ.map (Ty.subst s₀)) [] a (.ref τ') none ∧ True := by
      cases h with
      | deref ha => exact ⟨ha, trivial⟩
    obtain ⟨τ₁, C₁, n₁, hc₁, hn₁, hτ₁, hC₁, s₁, ha₁, hs₁, he₁⟩ := ih hΓ ha
    have hu := TySubst.agreeBelow_update s₁ (le_refl n₁) τ'
    refine ⟨.tvar n₁, (τ₁, .ref (.tvar n₁)) :: C₁, n₁ + 1, by constraints_eq,
      by omega, by simp, by below_tac, s₁.update n₁ τ', ha₁.trans (hu.mono hn₁), ?_,
      by simp [Ty.subst, TySubst.update]⟩
    refine TySubst.solves_cons.mpr ⟨?_, hs₁.congr hu hC₁⟩
    simp only [Ty.subst]
    rw [← Ty.subst_congr hu hτ₁, he₁]
    simp [TySubst.update]
  | assign a b iha ihb =>
    intro Γ n s₀ τ' hΓ h
    obtain ⟨τ'', rfl, ha, hb⟩ : ∃ τ'', τ' = .unit ∧
        Expr.HasType (Γ.map (Ty.subst s₀)) [] a (.ref τ'') none ∧
        Expr.HasType (Γ.map (Ty.subst s₀)) [] b τ'' none := by
      cases h with
      | assignLeft ha hb | assignRight ha hb => exact ⟨_, rfl, ha, hb⟩
    obtain ⟨τ₁, C₁, n₁, hc₁, hn₁, hτ₁, hC₁, s₁, ha₁, hs₁, he₁⟩ := iha hΓ ha
    rw [TyCtx.map_congr ha₁ hΓ] at hb
    obtain ⟨τ₂, C₂, n₂, hc₂, hn₂, hτ₂, hC₂, s₂, ha₂, hs₂, he₂⟩ :=
      ihb (fun τ hτ => (hΓ τ hτ).mono hn₁) hb
    obtain ⟨ha, hs₁', he₁'⟩ := Expr.constraints_chain hn₁ hτ₁ hC₁ ha₁ hs₁ ha₂
    refine ⟨.unit, (τ₁, .ref τ₂) :: (C₁ ++ C₂), n₂, by constraints_eq, by omega, by simp,
      by below_tac, s₂, ha, ?_, rfl⟩
    exact TySubst.solves_cons.mpr ⟨by simp [Ty.subst, he₁', he₁, he₂],
      TySubst.solves_append.mpr ⟨hs₁', hs₂⟩⟩
  | split a f g iha ihf ihg =>
    intro Γ n s₀ τ' hΓ h
    obtain ⟨τ'', ha, hf, hg⟩ : ∃ τ'', Expr.HasType (Γ.map (Ty.subst s₀)) [] a τ'' none ∧
        Expr.HasType (Γ.map (Ty.subst s₀)) [] f (.arrow .unit τ') none ∧
        Expr.HasType (Γ.map (Ty.subst s₀)) [] g
          (.arrow τ'' (.arrow (.arrow .unit τ'') τ')) none := by
      cases h with
      | split ha hf hg => exact ⟨_, ha, hf, hg⟩
    obtain ⟨τ₁, C₁, n₁, hc₁, hn₁, hτ₁, hC₁, s₁, ha₁, hs₁, he₁⟩ := iha hΓ ha
    rw [TyCtx.map_congr ha₁ hΓ] at hf hg
    obtain ⟨τ₂, C₂, n₂, hc₂, hn₂, hτ₂, hC₂, s₂, ha₂, hs₂, he₂⟩ :=
      ihf (fun τ hτ => (hΓ τ hτ).mono hn₁) hf
    rw [TyCtx.map_congr ha₂ (fun τ hτ => (hΓ τ hτ).mono hn₁)] at hg
    obtain ⟨τ₃, C₃, n₃, hc₃, hn₃, hτ₃, hC₃, s₃, ha₃, hs₃, he₃⟩ :=
      ihg (n := n₂) (fun τ hτ => (hΓ τ hτ).mono (by omega)) hg
    obtain ⟨ha₁₂, hs₁', he₁'⟩ := Expr.constraints_chain hn₁ hτ₁ hC₁ ha₁ hs₁ ha₂
    obtain ⟨ha₁₂₃, hs₁₂', he₁₂'⟩ := Expr.constraints_chain (by omega : n ≤ n₂) (hτ₁.mono hn₂)
      (Constraints.below_append.mpr ⟨hC₁.mono hn₂, hC₂⟩)
      ha₁₂ (TySubst.solves_append.mpr ⟨hs₁', hs₂⟩) ha₃
    have he₂' : τ₂.subst s₃ = τ₂.subst s₂ := (Ty.subst_congr ha₃ hτ₂).symm
    have hu := TySubst.agreeBelow_update s₃ (le_refl n₃) τ'
    refine ⟨.tvar n₃, (τ₂, .arrow .unit (.tvar n₃)) ::
      (τ₃, .arrow τ₁ (.arrow (.arrow .unit τ₁) (.tvar n₃))) :: (C₁ ++ C₂ ++ C₃), n₃ + 1,
      by constraints_eq, by omega, by simp, by below_tac, s₃.update n₃ τ',
      ha₁₂₃.trans (hu.mono (by omega)), ?_, by simp [Ty.subst, TySubst.update]⟩
    have hsall : (s₃.update n₃ τ').Solves (C₁ ++ C₂ ++ C₃) :=
      (TySubst.solves_append.mpr ⟨hs₁₂', hs₃⟩).congr hu (by below_tac)
    refine TySubst.solves_cons.mpr ⟨?_, TySubst.solves_cons.mpr ⟨?_, hsall⟩⟩
    · simp only [Ty.subst]
      rw [← Ty.subst_congr hu (hτ₂.mono hn₃), he₂', he₂]
      simp [TySubst.update]
    · simp only [Ty.subst]
      rw [← Ty.subst_congr hu (hτ₁.mono (by omega)), ← Ty.subst_congr hu hτ₃, he₁₂', he₁',
        he₁, he₃]
      simp [TySubst.update]
  | choiceSaved | splitSaved =>
    intro Γ n s₀ τ' _ h
    cases h

end Lot
