module

public import Lot.Typing.Rules
public import Lot.Metatheory.DeBruijn

@[expose] public section

namespace Lot

/-! ## Values -/

-- Γ, Σ ⊢ v : τ ⊣ r  ⟹  r = none  or  r = some Σ
theorem Expr.HasType.output_of_val {Γ : TyCtx} {S : StoreTy} {v : Value} {τ : Ty}
    {r : Option StoreTy} (h : Expr.HasType Γ S (.val v) τ r) : r = none ∨ r = some S := by
  cases h <;> simp

theorem Expr.HasType.none_of_val {Γ : TyCtx} {S : StoreTy} {v : Value} {τ : Ty}
    {r : Option StoreTy} : Expr.HasType Γ S (.val v) τ r → Expr.HasType Γ S (.val v) τ none
  | .noRuntimeNode h => h
  | .unit => .unit
  | .int n => .int n
  | .lam h => .lam h
  | .nil => .nil
  | .tuple h₁ h₂ => .tuple h₁ h₂
  | .loc h => .loc h

theorem Store.HasType.length_eq {Γ : TyCtx} {S : StoreTy} {σ : Store}
    (h : Store.HasType Γ S σ) : σ.length = S.length := by
  cases h with
  | intro h _ => exact h

/-! ## No-Runtime Lemma -/

theorem prefix_getElem? {α : Type} {l l' : List α} {i : Nat} {a : α}
    (hl : l <+: l') (h : l[i]? = some a) : l'[i]? = some a := by
  obtain ⟨t, rfl⟩ := hl
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

-- (b) Γ, Σ ⊢ e : τ ⊣ none  and  Σ ⊑ Σ'  ⟹  Γ, Σ' ⊢ e : τ ⊣ none
theorem Expr.HasType.noRuntime_extend {Γ : TyCtx} {S S' : StoreTy} {e : Expr} {τ : Ty}
    {r : Option StoreTy} :
    Expr.HasType Γ S e τ r → r = none → S <+: S' → Expr.HasType Γ S' e τ none
  | .var h, _, _ => .var h
  | .unit, _, _ => .unit
  | .int n, _, _ => .int n
  | .lam h, _, hS => .lam (h.noRuntime_extend rfl hS)
  | .nil, _, _ => .nil
  | .tuple h₁ h₂, _, hS => .tuple (h₁.noRuntime_extend rfl hS) (h₂.noRuntime_extend rfl hS)
  | .loc h, _, hS => .loc (prefix_getElem? hS h)
  | .appLeft h₁ h₂, hr, hS => .appLeft (h₁.noRuntime_extend hr hS) (h₂.noRuntime_extend rfl hS)
  | .appRight h₁ h₂, hr, hS => .appRight (h₁.noRuntime_extend rfl hS) (h₂.noRuntime_extend hr hS)
  | .fix h, hr, hS => .fix (h.noRuntime_extend hr hS)
  | .intOpLeft h₁ h₂, hr, hS =>
    .intOpLeft (h₁.noRuntime_extend hr hS) (h₂.noRuntime_extend rfl hS)
  | .intOpRight h₁ h₂, hr, hS =>
    .intOpRight (h₁.noRuntime_extend rfl hS) (h₂.noRuntime_extend hr hS)
  | .indexLeft h₁ h₂, hr, hS =>
    .indexLeft (h₁.noRuntime_extend hr hS) (h₂.noRuntime_extend rfl hS)
  | .indexRight h₁ h₂, hr, hS =>
    .indexRight (h₁.noRuntime_extend rfl hS) (h₂.noRuntime_extend hr hS)
  | .consLeft h₁ h₂, hr, hS =>
    .consLeft (h₁.noRuntime_extend hr hS) (h₂.noRuntime_extend rfl hS)
  | .consRight h₁ h₂, hr, hS =>
    .consRight (h₁.noRuntime_extend rfl hS) (h₂.noRuntime_extend hr hS)
  | .ref h, hr, hS => .ref (h.noRuntime_extend hr hS)
  | .deref h, hr, hS => .deref (h.noRuntime_extend hr hS)
  | .assignLeft h₁ h₂, hr, hS =>
    .assignLeft (h₁.noRuntime_extend hr hS) (h₂.noRuntime_extend rfl hS)
  | .assignRight h₁ h₂, hr, hS =>
    .assignRight (h₁.noRuntime_extend rfl hS) (h₂.noRuntime_extend hr hS)
  | .fail, _, _ => .fail
  | .choice h₁ h₂, _, hS => .choice (h₁.noRuntime_extend rfl hS) (h₂.noRuntime_extend rfl hS)
  | .split h₁ h₂ h₃, _, hS =>
    .split (h₁.noRuntime_extend rfl hS) (h₂.noRuntime_extend rfl hS) (h₃.noRuntime_extend rfl hS)
  | .noRuntimeNode _, hr, _ => nomatch hr
  | .choiceSaved _ _ _ _, hr, _ => nomatch hr
  | .splitSaved _ _ _ _ _, hr, _ => nomatch hr

-- (a) Γ, Σ ⊢ e : τ ⊣ none  and  Γ, Σ ⊢ e : τ' ⊣ some Σc  ⟹  Σc = Σ
theorem Expr.HasType.noRuntime_eq {Γ : TyCtx} {S Sc : StoreTy} {e : Expr} {τ τ' : Ty}
    {r : Option StoreTy} :
    Expr.HasType Γ S e τ' r → r = some Sc → Expr.HasType Γ S e τ none → Sc = S
  | .noRuntimeNode _, hr, _ => (Option.some.inj hr).symm
  | .appLeft h₁ _, hr, h => by
    cases h with
    | appLeft h _ | appRight h _ => exact h₁.noRuntime_eq hr h
  | .appRight _ h₂, hr, h => by
    cases h with
    | appLeft _ h | appRight _ h => exact h₂.noRuntime_eq hr h
  | .fix h₁, hr, h => by
    cases h with
    | fix h => exact h₁.noRuntime_eq hr h
  | .intOpLeft h₁ _, hr, h => by
    cases h with
    | intOpLeft h _ | intOpRight h _ => exact h₁.noRuntime_eq hr h
  | .intOpRight _ h₂, hr, h => by
    cases h with
    | intOpLeft _ h | intOpRight _ h => exact h₂.noRuntime_eq hr h
  | .indexLeft h₁ _, hr, h => by
    cases h with
    | indexLeft h _ | indexRight h _ => exact h₁.noRuntime_eq hr h
  | .indexRight _ h₂, hr, h => by
    cases h with
    | indexLeft _ h | indexRight _ h => exact h₂.noRuntime_eq hr h
  | .consLeft h₁ _, hr, h => by
    cases h with
    | consLeft h _ | consRight h _ => exact h₁.noRuntime_eq hr h
  | .consRight _ h₂, hr, h => by
    cases h with
    | consLeft _ h | consRight _ h => exact h₂.noRuntime_eq hr h
  | .ref h₁, hr, h => by
    cases h with
    | ref h => exact h₁.noRuntime_eq hr h
  | .deref h₁, hr, h => by
    cases h with
    | deref h => exact h₁.noRuntime_eq hr h
  | .assignLeft h₁ _, hr, h => by
    cases h with
    | assignLeft h _ | assignRight h _ => exact h₁.noRuntime_eq hr h
  | .assignRight _ h₂, hr, h => by
    cases h with
    | assignLeft _ h | assignRight _ h => exact h₂.noRuntime_eq hr h
  | .choiceSaved _ _ _ _, _, h => nomatch h
  | .splitSaved _ _ _ _ _, _, h => nomatch h

/-! ## Prefix Lemma -/

-- Γ, Σ ⊢ e : τ ⊣ some Σc  ⟹  Σ ⊑ Σc
theorem Expr.HasType.outer_prefix {Γ : TyCtx} {S Sc : StoreTy} {e : Expr} {τ : Ty}
    {r : Option StoreTy} : Expr.HasType Γ S e τ r → r = some Sc → S <+: Sc
  | .noRuntimeNode _, hr => Option.some.inj hr ▸ List.prefix_refl _
  | .appLeft h _, hr | .appRight _ h, hr | .fix h, hr | .intOpLeft h _, hr | .intOpRight _ h, hr
  | .indexLeft h _, hr | .indexRight _ h, hr | .consLeft h _, hr | .consRight _ h, hr
  | .ref h, hr | .deref h, hr | .assignLeft h _, hr | .assignRight _ h, hr => h.outer_prefix hr
  | .choiceSaved _ hS h _, hr | .splitSaved _ hS h _ _, hr =>
    hS.trans (h.outer_prefix (Option.some.inj hr ▸ rfl))

/-! ## Stores -/

theorem Store.HasType.append {Γ : TyCtx} {S : StoreTy} {σ : Store} {v : Value} {τ : Ty}
    (hσ : Store.HasType Γ S σ) (hv : Expr.HasType Γ S (.val v) τ none) :
    Store.HasType Γ (S ++ [τ]) (σ ++ [v]) := by
  cases hσ with
  | intro hlen hvals =>
    have hS : S <+: S ++ [τ] := List.prefix_append _ _
    refine .intro (by simp [hlen]) fun ℓ w τ' hw hτ' => ?_
    rcases Nat.lt_or_ge ℓ σ.length with hℓ | hℓ
    · rw [List.getElem?_append_left hℓ] at hw
      rw [List.getElem?_append_left (hlen ▸ hℓ)] at hτ'
      exact (hvals ℓ w τ' hw hτ').noRuntime_extend rfl hS
    · rw [List.getElem?_append_right hℓ] at hw
      rw [List.getElem?_append_right (hlen ▸ hℓ)] at hτ'
      rw [hlen] at hw
      cases hk : ℓ - S.length with
      | zero =>
        simp [hk] at hw hτ'
        subst hw hτ'
        exact hv.noRuntime_extend rfl hS
      | succ k => simp [hk] at hw

theorem Store.HasType.set {Γ : TyCtx} {S : StoreTy} {σ : Store} {ℓ : Nat} {v : Value} {τ : Ty}
    (hσ : Store.HasType Γ S σ) (hℓ : S[ℓ]? = some τ) (hv : Expr.HasType Γ S (.val v) τ none) :
    Store.HasType Γ S (σ.set ℓ v) := by
  cases hσ with
  | intro hlen hvals =>
    refine .intro (by simp [hlen]) fun ℓ' w τ' hw hτ' => ?_
    rw [List.getElem?_set] at hw
    split at hw
    · subst ℓ'
      split at hw
      · cases hw
        rw [hℓ] at hτ'
        cases hτ'
        exact hv
      · cases hw
    · exact hvals ℓ' w τ' hw hτ'

/-! ## Scope -/

theorem Expr.HasType.isWellScoped {Γ : TyCtx} {S : StoreTy} {e : Expr} {τ : Ty}
    {r : Option StoreTy} : Expr.HasType Γ S e τ r → r = none → e.IsWellScoped Γ.length
  | .var h, _ => (List.getElem?_eq_some_iff.mp h).1
  | .unit, _ | .int _, _ | .nil, _ | .loc _, _ | .fail, _ => trivial
  | .lam h, _ => h.isWellScoped rfl
  | .tuple h₁ h₂, _ => ⟨h₁.isWellScoped rfl, h₂.isWellScoped rfl⟩
  | .appLeft h₁ h₂, hr | .intOpLeft h₁ h₂, hr | .indexLeft h₁ h₂, hr | .consLeft h₁ h₂, hr
  | .assignLeft h₁ h₂, hr => ⟨h₁.isWellScoped hr, h₂.isWellScoped rfl⟩
  | .appRight h₁ h₂, hr | .intOpRight h₁ h₂, hr | .indexRight h₁ h₂, hr | .consRight h₁ h₂, hr
  | .assignRight h₁ h₂, hr => ⟨h₁.isWellScoped rfl, h₂.isWellScoped hr⟩
  | .fix h, hr | .ref h, hr | .deref h, hr => h.isWellScoped hr
  | .choice h₁ h₂, _ => ⟨h₁.isWellScoped rfl, h₂.isWellScoped rfl⟩
  | .split h₁ h₂ h₃, _ => ⟨h₁.isWellScoped rfl, h₂.isWellScoped rfl, h₃.isWellScoped rfl⟩
  | .noRuntimeNode _, hr | .choiceSaved _ _ _ _, hr | .splitSaved _ _ _ _ _, hr => nomatch hr

end Lot
