module

public import Lot.Metatheory.Typing

@[expose] public section

namespace Lot

/-! ## Shift Lemma -/

theorem getElem?_shiftUp {α : Type} (Γ₁ Γ₂ : List α) (a : α) (n : Nat) :
    (Γ₁ ++ a :: Γ₂)[shiftIndex 1 Γ₁.length n]? = (Γ₁ ++ Γ₂)[n]? := by
  simp only [shiftIndex, Int.ofNat_eq_natCast]
  split
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    have : ((n : Int) + 1).toNat - Γ₁.length = (n - Γ₁.length) + 1 := by omega
    rw [this, List.getElem?_cons_succ]

theorem getElem?_shiftDown {α : Type} (Γ₁ Γ₂ : List α) (a : α) {n : Nat}
    (hn : n ≠ Γ₁.length) :
    (Γ₁ ++ Γ₂)[shiftIndex (-1) Γ₁.length n]? = (Γ₁ ++ a :: Γ₂)[n]? := by
  simp only [shiftIndex, Int.ofNat_eq_natCast]
  split
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    have : n - Γ₁.length = (((n : Int) + -1).toNat - Γ₁.length) + 1 := by omega
    rw [this, List.getElem?_cons_succ]

-- (a) Γ₁ ++ Γ₂, Σ ⊢ e : τ ⊣ none  ⟹  Γ₁ ++ (τ₀ :: Γ₂), Σ ⊢ e.shift 1 |Γ₁| : τ ⊣ none
theorem Expr.HasType.shift_up {Γ : TyCtx} {S : StoreTy} {e : Expr} {τ : Ty}
    {r : Option StoreTy} :
    Expr.HasType Γ S e τ r → r = none → ∀ {Γ₁ Γ₂ : TyCtx} (τ₀ : Ty), Γ = Γ₁ ++ Γ₂ →
      Expr.HasType (Γ₁ ++ τ₀ :: Γ₂) S (e.shift 1 Γ₁.length) τ none
  | .var h, _, Γ₁, Γ₂, τ₀, hΓ => by
    subst hΓ
    exact .var ((getElem?_shiftUp Γ₁ Γ₂ τ₀ _).trans h)
  | .unit, _, _, _, _, _ => .unit
  | .int n, _, _, _, _, _ => .int n
  | .lam (τ₁ := τ₁) h, _, Γ₁, _, τ₀, hΓ => by
    subst hΓ
    exact .lam (h.shift_up rfl (Γ₁ := τ₁ :: Γ₁) τ₀ rfl)
  | .nil, _, _, _, _, _ => .nil
  | .tuple h₁ h₂, _, _, _, τ₀, hΓ => .tuple (h₁.shift_up rfl τ₀ hΓ) (h₂.shift_up rfl τ₀ hΓ)
  | .loc h, _, _, _, _, _ => .loc h
  | .appLeft h₁ h₂, hr, _, _, τ₀, hΓ => .appLeft (h₁.shift_up hr τ₀ hΓ) (h₂.shift_up rfl τ₀ hΓ)
  | .appRight h₁ h₂, hr, _, _, τ₀, hΓ => .appRight (h₁.shift_up rfl τ₀ hΓ) (h₂.shift_up hr τ₀ hΓ)
  | .fix h, hr, _, _, τ₀, hΓ => .fix (h.shift_up hr τ₀ hΓ)
  | .intOpLeft h₁ h₂, hr, _, _, τ₀, hΓ =>
    .intOpLeft (h₁.shift_up hr τ₀ hΓ) (h₂.shift_up rfl τ₀ hΓ)
  | .intOpRight h₁ h₂, hr, _, _, τ₀, hΓ =>
    .intOpRight (h₁.shift_up rfl τ₀ hΓ) (h₂.shift_up hr τ₀ hΓ)
  | .indexLeft h₁ h₂, hr, _, _, τ₀, hΓ =>
    .indexLeft (h₁.shift_up hr τ₀ hΓ) (h₂.shift_up rfl τ₀ hΓ)
  | .indexRight h₁ h₂, hr, _, _, τ₀, hΓ =>
    .indexRight (h₁.shift_up rfl τ₀ hΓ) (h₂.shift_up hr τ₀ hΓ)
  | .consLeft h₁ h₂, hr, _, _, τ₀, hΓ =>
    .consLeft (h₁.shift_up hr τ₀ hΓ) (h₂.shift_up rfl τ₀ hΓ)
  | .consRight h₁ h₂, hr, _, _, τ₀, hΓ =>
    .consRight (h₁.shift_up rfl τ₀ hΓ) (h₂.shift_up hr τ₀ hΓ)
  | .ref h, hr, _, _, τ₀, hΓ => .ref (h.shift_up hr τ₀ hΓ)
  | .deref h, hr, _, _, τ₀, hΓ => .deref (h.shift_up hr τ₀ hΓ)
  | .assignLeft h₁ h₂, hr, _, _, τ₀, hΓ =>
    .assignLeft (h₁.shift_up hr τ₀ hΓ) (h₂.shift_up rfl τ₀ hΓ)
  | .assignRight h₁ h₂, hr, _, _, τ₀, hΓ =>
    .assignRight (h₁.shift_up rfl τ₀ hΓ) (h₂.shift_up hr τ₀ hΓ)
  | .fail, _, _, _, _, _ => .fail
  | .choice h₁ h₂, _, _, _, τ₀, hΓ => .choice (h₁.shift_up rfl τ₀ hΓ) (h₂.shift_up rfl τ₀ hΓ)
  | .split h₁ h₂ h₃, _, _, _, τ₀, hΓ =>
    .split (h₁.shift_up rfl τ₀ hΓ) (h₂.shift_up rfl τ₀ hΓ) (h₃.shift_up rfl τ₀ hΓ)
  | .noRuntimeNode _, hr, _, _, _, _ | .choiceSaved _ _ _ _, hr, _, _, _, _
  | .splitSaved _ _ _ _ _, hr, _, _, _, _ => nomatch hr

-- (b) Γ₁ ++ (τ₀ :: Γ₂), Σ ⊢ e : τ ⊣ none  and  e does not use |Γ₁|
--     ⟹  Γ₁ ++ Γ₂, Σ ⊢ e.shift (-1) |Γ₁| : τ ⊣ none
theorem Expr.HasType.shift_down {Γ : TyCtx} {S : StoreTy} {e : Expr} {τ : Ty}
    {r : Option StoreTy} :
    Expr.HasType Γ S e τ r → r = none → ∀ {Γ₁ Γ₂ : TyCtx} {τ₀ : Ty}, Γ = Γ₁ ++ τ₀ :: Γ₂ →
      e.IsWellScopedAvoiding Γ.length Γ₁.length →
        Expr.HasType (Γ₁ ++ Γ₂) S (e.shift (-1) Γ₁.length) τ none
  | .var h, _, Γ₁, Γ₂, τ₀, hΓ, ha => by
    subst hΓ
    exact .var ((getElem?_shiftDown Γ₁ Γ₂ τ₀ ha.2).trans h)
  | .unit, _, _, _, _, _, _ => .unit
  | .int n, _, _, _, _, _, _ => .int n
  | .lam (τ₁ := τ₁) h, _, Γ₁, _, _, hΓ, ha => by
    subst hΓ
    exact .lam (h.shift_down rfl (Γ₁ := τ₁ :: Γ₁) rfl ha)
  | .nil, _, _, _, _, _, _ => .nil
  | .tuple h₁ h₂, _, _, _, _, hΓ, ha =>
    .tuple (h₁.shift_down rfl hΓ ha.1) (h₂.shift_down rfl hΓ ha.2)
  | .loc h, _, _, _, _, _, _ => .loc h
  | .appLeft h₁ h₂, hr, _, _, _, hΓ, ha =>
    .appLeft (h₁.shift_down hr hΓ ha.1) (h₂.shift_down rfl hΓ ha.2)
  | .appRight h₁ h₂, hr, _, _, _, hΓ, ha =>
    .appRight (h₁.shift_down rfl hΓ ha.1) (h₂.shift_down hr hΓ ha.2)
  | .fix h, hr, _, _, _, hΓ, ha => .fix (h.shift_down hr hΓ ha)
  | .intOpLeft h₁ h₂, hr, _, _, _, hΓ, ha =>
    .intOpLeft (h₁.shift_down hr hΓ ha.1) (h₂.shift_down rfl hΓ ha.2)
  | .intOpRight h₁ h₂, hr, _, _, _, hΓ, ha =>
    .intOpRight (h₁.shift_down rfl hΓ ha.1) (h₂.shift_down hr hΓ ha.2)
  | .indexLeft h₁ h₂, hr, _, _, _, hΓ, ha =>
    .indexLeft (h₁.shift_down hr hΓ ha.1) (h₂.shift_down rfl hΓ ha.2)
  | .indexRight h₁ h₂, hr, _, _, _, hΓ, ha =>
    .indexRight (h₁.shift_down rfl hΓ ha.1) (h₂.shift_down hr hΓ ha.2)
  | .consLeft h₁ h₂, hr, _, _, _, hΓ, ha =>
    .consLeft (h₁.shift_down hr hΓ ha.1) (h₂.shift_down rfl hΓ ha.2)
  | .consRight h₁ h₂, hr, _, _, _, hΓ, ha =>
    .consRight (h₁.shift_down rfl hΓ ha.1) (h₂.shift_down hr hΓ ha.2)
  | .ref h, hr, _, _, _, hΓ, ha => .ref (h.shift_down hr hΓ ha)
  | .deref h, hr, _, _, _, hΓ, ha => .deref (h.shift_down hr hΓ ha)
  | .assignLeft h₁ h₂, hr, _, _, _, hΓ, ha =>
    .assignLeft (h₁.shift_down hr hΓ ha.1) (h₂.shift_down rfl hΓ ha.2)
  | .assignRight h₁ h₂, hr, _, _, _, hΓ, ha =>
    .assignRight (h₁.shift_down rfl hΓ ha.1) (h₂.shift_down hr hΓ ha.2)
  | .fail, _, _, _, _, _, _ => .fail
  | .choice h₁ h₂, _, _, _, _, hΓ, ha =>
    .choice (h₁.shift_down rfl hΓ ha.1) (h₂.shift_down rfl hΓ ha.2)
  | .split h₁ h₂ h₃, _, _, _, _, hΓ, ha =>
    .split (h₁.shift_down rfl hΓ ha.1) (h₂.shift_down rfl hΓ ha.2.1)
      (h₃.shift_down rfl hΓ ha.2.2)
  | .noRuntimeNode _, hr, _, _, _, _, _ | .choiceSaved _ _ _ _, hr, _, _, _, _, _
  | .splitSaved _ _ _ _ _, hr, _, _, _, _, _ => nomatch hr

/-! ## Substitution Lemma -/

-- Γ, Σ ⊢ e : τ ⊣ none    Γ(m) = τ₁    Γ, Σ ⊢ s : τ₁ ⊣ none  ⟹  Γ, Σ ⊢ e.subst m s : τ ⊣ none
theorem Expr.HasType.subst {Γ : TyCtx} {S : StoreTy} {e : Expr} {τ : Ty} {r : Option StoreTy} :
    Expr.HasType Γ S e τ r → r = none → ∀ {m : Nat} {τ₁ : Ty} {s : Expr}, Γ[m]? = some τ₁ →
      Expr.HasType Γ S s τ₁ none → Expr.HasType Γ S (e.subst m s) τ none
  | .var (x := x) h, _, m, _, _, hm, hs => by
    simp only [Expr.subst]
    split
    · subst x
      rw [hm] at h
      cases h
      exact hs
    · exact .var h
  | .unit, _, _, _, _, _, _ => .unit
  | .int n, _, _, _, _, _, _ => .int n
  | .lam (τ₁ := τ₂) h, _, _, _, _, hm, hs =>
    .lam (h.subst rfl hm (hs.shift_up rfl (Γ₁ := []) τ₂ rfl))
  | .nil, _, _, _, _, _, _ => .nil
  | .tuple h₁ h₂, _, _, _, _, hm, hs => .tuple (h₁.subst rfl hm hs) (h₂.subst rfl hm hs)
  | .loc h, _, _, _, _, _, _ => .loc h
  | .appLeft h₁ h₂, hr, _, _, _, hm, hs => .appLeft (h₁.subst hr hm hs) (h₂.subst rfl hm hs)
  | .appRight h₁ h₂, hr, _, _, _, hm, hs => .appRight (h₁.subst rfl hm hs) (h₂.subst hr hm hs)
  | .fix h, hr, _, _, _, hm, hs => .fix (h.subst hr hm hs)
  | .intOpLeft h₁ h₂, hr, _, _, _, hm, hs => .intOpLeft (h₁.subst hr hm hs) (h₂.subst rfl hm hs)
  | .intOpRight h₁ h₂, hr, _, _, _, hm, hs => .intOpRight (h₁.subst rfl hm hs) (h₂.subst hr hm hs)
  | .indexLeft h₁ h₂, hr, _, _, _, hm, hs => .indexLeft (h₁.subst hr hm hs) (h₂.subst rfl hm hs)
  | .indexRight h₁ h₂, hr, _, _, _, hm, hs => .indexRight (h₁.subst rfl hm hs) (h₂.subst hr hm hs)
  | .consLeft h₁ h₂, hr, _, _, _, hm, hs => .consLeft (h₁.subst hr hm hs) (h₂.subst rfl hm hs)
  | .consRight h₁ h₂, hr, _, _, _, hm, hs => .consRight (h₁.subst rfl hm hs) (h₂.subst hr hm hs)
  | .ref h, hr, _, _, _, hm, hs => .ref (h.subst hr hm hs)
  | .deref h, hr, _, _, _, hm, hs => .deref (h.subst hr hm hs)
  | .assignLeft h₁ h₂, hr, _, _, _, hm, hs =>
    .assignLeft (h₁.subst hr hm hs) (h₂.subst rfl hm hs)
  | .assignRight h₁ h₂, hr, _, _, _, hm, hs =>
    .assignRight (h₁.subst rfl hm hs) (h₂.subst hr hm hs)
  | .fail, _, _, _, _, _, _ => .fail
  | .choice h₁ h₂, _, _, _, _, hm, hs => .choice (h₁.subst rfl hm hs) (h₂.subst rfl hm hs)
  | .split h₁ h₂ h₃, _, _, _, _, hm, hs =>
    .split (h₁.subst rfl hm hs) (h₂.subst rfl hm hs) (h₃.subst rfl hm hs)
  | .noRuntimeNode _, hr, _, _, _, _, _ | .choiceSaved _ _ _ _, hr, _, _, _, _, _
  | .splitSaved _ _ _ _ _, hr, _, _, _, _, _ => nomatch hr

/-! ## β-reduction and thunks -/

-- (τ₁ :: Γ), Σ ⊢ e : τ ⊣ none    Γ, Σ ⊢ a : τ₁ ⊣ none  ⟹  Γ, Σ ⊢ e{a/x} : τ ⊣ none
theorem Expr.HasType.betaReduce {Γ : TyCtx} {S : StoreTy} {e a : Expr} {τ₁ τ : Ty}
    (he : Expr.HasType (τ₁ :: Γ) S e τ none) (ha : Expr.HasType Γ S a τ₁ none) :
    Expr.HasType Γ S (e.betaReduce a) τ none := by
  have ha' : Expr.HasType (τ₁ :: Γ) S (a.shift 1 0) τ₁ none :=
    ha.shift_up rfl (Γ₁ := []) τ₁ rfl
  have hs := he.subst rfl (m := 0) rfl ha'
  have havoid : (e.subst 0 (a.shift 1 0)).IsWellScopedAvoiding (τ₁ :: Γ).length 0 :=
    (he.isWellScoped rfl).subst_avoidsTarget
      ((ha.isWellScoped rfl).shiftUp_avoidsInsertedBinder (Nat.zero_le _))
  exact hs.shift_down rfl (Γ₁ := []) rfl havoid

theorem Expr.HasType.delay {Γ : TyCtx} {S : StoreTy} {e : Expr} {τ : Ty} (τ₀ : Ty)
    (h : Expr.HasType Γ S e τ none) : Expr.HasType Γ S e.delay (.arrow τ₀ τ) none :=
  .lam (h.shift_up rfl (Γ₁ := []) τ₀ rfl)

end Lot
