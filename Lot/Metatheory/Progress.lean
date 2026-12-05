module

public import Lot.Typing.Rules

@[expose] public section

namespace Lot

/-! ## Lifting a step through `O` -/

/-- `O[O']`: `O'` put into the hole of `O`. -/
def OrdinaryCtx.comp : OrdinaryCtx → OrdinaryCtx → OrdinaryCtx
  | .hole, O' => O'
  | .appFun O e, O' => .appFun (O.comp O') e
  | .appArg v O, O' => .appArg v (O.comp O')
  | .fixArg O, O' => .fixArg (O.comp O')
  | .intOpLeft op O e, O' => .intOpLeft op (O.comp O') e
  | .intOpRight op v O, O' => .intOpRight op v (O.comp O')
  | .indexTuple O e, O' => .indexTuple (O.comp O') e
  | .indexPos v O, O' => .indexPos v (O.comp O')
  | .consHead O e, O' => .consHead (O.comp O') e
  | .consTail v O, O' => .consTail v (O.comp O')
  | .refArg O, O' => .refArg (O.comp O')
  | .derefArg O, O' => .derefArg (O.comp O')
  | .assignLoc O e, O' => .assignLoc (O.comp O') e
  | .assignVal v O, O' => .assignVal v (O.comp O')

-- O[O'][x] = O[O'[x]]
theorem OrdinaryCtx.plug_comp (O O' : OrdinaryCtx) (x : Expr) :
    (O.comp O').plug x = O.plug (O'.plug x) := by
  induction O <;> simp_all [OrdinaryCtx.comp, OrdinaryCtx.plug]

theorem OrdinaryCtx.comp_ne_hole {O : OrdinaryCtx} (hO : O ≠ .hole) (O' : OrdinaryCtx) :
    O.comp O' ≠ .hole := by
  cases O <;> simp_all [OrdinaryCtx.comp]

-- ⟨e, σ⟩ → c  and  O ≠ [·]  ⟹  ⟨O[e], σ⟩ takes a step
theorem IsReduction.lift {O : OrdinaryCtx} (hO : O ≠ .hole) {e : Expr} {σ : Store} {c : Config}
    (h : IsReduction (e, σ) c) : ∃ c', IsReduction (O.plug e, σ) c' := by
  cases h with
  | ordinary O' h =>
    rw [← OrdinaryCtx.plug_comp]
    exact ⟨_, .ordinary (O.comp O') h⟩
  | ordinaryFail O' _ =>
    rw [← OrdinaryCtx.plug_comp]
    exact ⟨_, .ordinaryFail (O.comp O') (OrdinaryCtx.comp_ne_hole hO O')⟩
  | ordinaryChoice O' _ a b =>
    rw [← OrdinaryCtx.plug_comp]
    exact ⟨_, .ordinaryChoice (O.comp O') (OrdinaryCtx.comp_ne_hole hO O') a b⟩
  | choiceFail _ | choiceExpose _ _ _ | enterChoice _ _ =>
    exact ⟨_, .ordinaryChoice O hO _ _⟩

/-- The operand in `O` is a head form or takes a step: either it is a value, or `O[e]` takes a
step. -/
theorem OrdinaryCtx.val_or_step (O : OrdinaryCtx) (hO : O ≠ .hole) {e : Expr} {σ : Store}
    (h : IsHeadForm e ∨ ∃ c, IsReduction (e, σ) c) :
    (∃ v, e = .val v) ∨ ∃ c', IsReduction (O.plug e, σ) c' := by
  rcases h with h | ⟨_, h⟩
  · cases h with
    | fail => exact .inr ⟨_, .ordinaryFail O hO⟩
    | val v => exact .inl ⟨v, rfl⟩
    | choice v e => exact .inr ⟨_, .ordinaryChoice O hO _ _⟩
  · exact .inr (h.lift hO)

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

/-- The store typing of a value's output is `Σ`. -/
theorem Expr.HasType.store_of_val {Γ : TyCtx} {S : StoreTy} {v : Value} {τ : Ty}
    {r : Option StoreTy} {σ : Store} (h : Expr.HasType Γ S (.val v) τ r)
    (hσ : Store.HasType Γ (r.getD S) σ) : Store.HasType Γ S σ := by
  rcases h.output_of_val with rfl | rfl <;> exact hσ

/-! ## Canonical forms -/

theorem Expr.HasType.canonical_arrow {Γ : TyCtx} {S : StoreTy} {v : Value} {τ₁ τ₂ : Ty}
    {r : Option StoreTy} (h : Expr.HasType Γ S (.val v) (.arrow τ₁ τ₂) r) : ∃ e, v = .lam e := by
  cases h.none_of_val with
  | lam _ => exact ⟨_, rfl⟩

theorem Expr.HasType.canonical_int {Γ : TyCtx} {S : StoreTy} {v : Value} {r : Option StoreTy}
    (h : Expr.HasType Γ S (.val v) .int r) : ∃ n, v = .int n := by
  cases h.none_of_val with
  | int n => exact ⟨n, rfl⟩

theorem Expr.HasType.canonical_list {Γ : TyCtx} {S : StoreTy} {v : Value} {τ : Ty}
    {r : Option StoreTy} (h : Expr.HasType Γ S (.val v) (.list τ) r) : ∃ t, v = .tuple t := by
  cases h.none_of_val with
  | nil => exact ⟨_, rfl⟩
  | tuple _ _ => exact ⟨_, rfl⟩

theorem Expr.HasType.canonical_ref {Γ : TyCtx} {S : StoreTy} {v : Value} {τ : Ty}
    {r : Option StoreTy} (h : Expr.HasType Γ S (.val v) (.ref τ) r) :
    ∃ ℓ, v = .loc ℓ ∧ ℓ < S.length := by
  cases h.none_of_val with
  | loc h => exact ⟨_, rfl, (List.getElem?_eq_some_iff.mp h).1⟩

/-! ## Progress -/

-- ·, Σ ⊢ e : τ ⊣ r    ·, r.getD Σ ⊢ σ  ⟹  e is a head form, or ⟨e, σ⟩ takes a step
theorem Expr.HasType.progress {Γ : TyCtx} {S : StoreTy} {e : Expr} {τ : Ty}
    {r : Option StoreTy} {σ : Store} :
    Expr.HasType Γ S e τ r → Γ = [] → Store.HasType Γ (r.getD S) σ →
      IsHeadForm e ∨ ∃ c, IsReduction (e, σ) c
  | .var h, hΓ, _ => by subst hΓ; simp at h
  | .unit, _, _ | .int _, _, _ | .lam _, _, _ | .nil, _, _ | .tuple _ _, _, _ | .loc _, _, _ =>
    .inl (.val _)
  | .appLeft (e₂ := e₂) h₁ h₂, hΓ, hσ => by
    rcases OrdinaryCtx.val_or_step (.appFun .hole e₂) (by simp) (h₁.progress hΓ hσ) with
      ⟨v, rfl⟩ | h
    · rcases OrdinaryCtx.val_or_step (.appArg v .hole) (by simp)
          (h₂.progress hΓ (h₁.store_of_val hσ)) with ⟨w, rfl⟩ | h
      · obtain ⟨e, rfl⟩ := h₁.canonical_arrow
        exact .inr ⟨_, .ordinary .hole (.beta e w)⟩
      · exact .inr h
    · exact .inr h
  | .appRight (v := v) h₁ h₂, hΓ, hσ => by
    rcases OrdinaryCtx.val_or_step (.appArg v .hole) (by simp) (h₂.progress hΓ hσ) with
      ⟨w, rfl⟩ | h
    · obtain ⟨e, rfl⟩ := h₁.canonical_arrow
      exact .inr ⟨_, .ordinary .hole (.beta e w)⟩
    · exact .inr h
  | .fix h, hΓ, hσ => by
    rcases OrdinaryCtx.val_or_step (.fixArg .hole) (by simp) (h.progress hΓ hσ) with
      ⟨v, rfl⟩ | h'
    · obtain ⟨e, rfl⟩ := h.canonical_arrow
      exact .inr ⟨_, .ordinary .hole (.fixUnfold e)⟩
    · exact .inr h'
  | .intOpLeft (op := op) (e₂ := e₂) h₁ h₂, hΓ, hσ => by
    rcases OrdinaryCtx.val_or_step (.intOpLeft op .hole e₂) (by simp) (h₁.progress hΓ hσ) with
      ⟨v, rfl⟩ | h
    · rcases OrdinaryCtx.val_or_step (.intOpRight op v .hole) (by simp)
          (h₂.progress hΓ (h₁.store_of_val hσ)) with ⟨w, rfl⟩ | h
      · obtain ⟨n₁, rfl⟩ := h₁.canonical_int
        obtain ⟨n₂, rfl⟩ := h₂.canonical_int
        exact .inr ⟨_, .ordinary .hole (.intOpEval op n₁ n₂)⟩
      · exact .inr h
    · exact .inr h
  | .intOpRight (op := op) (v := v) h₁ h₂, hΓ, hσ => by
    rcases OrdinaryCtx.val_or_step (.intOpRight op v .hole) (by simp) (h₂.progress hΓ hσ) with
      ⟨w, rfl⟩ | h
    · obtain ⟨n₁, rfl⟩ := h₁.canonical_int
      obtain ⟨n₂, rfl⟩ := h₂.canonical_int
      exact .inr ⟨_, .ordinary .hole (.intOpEval op n₁ n₂)⟩
    · exact .inr h
  | .indexLeft (e₂ := e₂) h₁ h₂, hΓ, hσ => by
    rcases OrdinaryCtx.val_or_step (.indexTuple .hole e₂) (by simp) (h₁.progress hΓ hσ) with
      ⟨v, rfl⟩ | h
    · rcases OrdinaryCtx.val_or_step (.indexPos v .hole) (by simp)
          (h₂.progress hΓ (h₁.store_of_val hσ)) with ⟨w, rfl⟩ | h
      · obtain ⟨t, rfl⟩ := h₁.canonical_list
        obtain ⟨n, rfl⟩ := h₂.canonical_int
        exact .inr ⟨_, .ordinary .hole (.indexEval t n)⟩
      · exact .inr h
    · exact .inr h
  | .indexRight (v := v) h₁ h₂, hΓ, hσ => by
    rcases OrdinaryCtx.val_or_step (.indexPos v .hole) (by simp) (h₂.progress hΓ hσ) with
      ⟨w, rfl⟩ | h
    · obtain ⟨t, rfl⟩ := h₁.canonical_list
      obtain ⟨n, rfl⟩ := h₂.canonical_int
      exact .inr ⟨_, .ordinary .hole (.indexEval t n)⟩
    · exact .inr h
  | .consLeft (e₂ := e₂) h₁ h₂, hΓ, hσ => by
    rcases OrdinaryCtx.val_or_step (.consHead .hole e₂) (by simp) (h₁.progress hΓ hσ) with
      ⟨v, rfl⟩ | h
    · rcases OrdinaryCtx.val_or_step (.consTail v .hole) (by simp)
          (h₂.progress hΓ (h₁.store_of_val hσ)) with ⟨w, rfl⟩ | h
      · obtain ⟨t, rfl⟩ := h₂.canonical_list
        exact .inr ⟨_, .ordinary .hole (.consTuple v t)⟩
      · exact .inr h
    · exact .inr h
  | .consRight (v := v) _ h₂, hΓ, hσ => by
    rcases OrdinaryCtx.val_or_step (.consTail v .hole) (by simp) (h₂.progress hΓ hσ) with
      ⟨w, rfl⟩ | h
    · obtain ⟨t, rfl⟩ := h₂.canonical_list
      exact .inr ⟨_, .ordinary .hole (.consTuple v t)⟩
    · exact .inr h
  | .ref h, hΓ, hσ => by
    rcases OrdinaryCtx.val_or_step (.refArg .hole) (by simp) (h.progress hΓ hσ) with
      ⟨v, rfl⟩ | h'
    · exact .inr ⟨_, .ordinary .hole (.alloc v)⟩
    · exact .inr h'
  | .deref h, hΓ, hσ => by
    rcases OrdinaryCtx.val_or_step (.derefArg .hole) (by simp) (h.progress hΓ hσ) with
      ⟨v, rfl⟩ | h'
    · obtain ⟨ℓ, rfl, hℓ⟩ := h.canonical_ref
      have hℓ' : ℓ < σ.length := (h.store_of_val hσ).length_eq ▸ hℓ
      exact .inr ⟨_, .ordinary .hole (.deref ℓ σ[ℓ] (List.getElem?_eq_getElem hℓ'))⟩
    · exact .inr h'
  | .assignLeft (e₂ := e₂) h₁ h₂, hΓ, hσ => by
    rcases OrdinaryCtx.val_or_step (.assignLoc .hole e₂) (by simp) (h₁.progress hΓ hσ) with
      ⟨v, rfl⟩ | h
    · have hσ' := h₁.store_of_val hσ
      rcases OrdinaryCtx.val_or_step (.assignVal v .hole) (by simp) (h₂.progress hΓ hσ') with
        ⟨w, rfl⟩ | h
      · obtain ⟨ℓ, rfl, hℓ⟩ := h₁.canonical_ref
        exact .inr ⟨_, .ordinary .hole (.assign ℓ w (hσ'.length_eq ▸ hℓ))⟩
      · exact .inr h
    · exact .inr h
  | .assignRight (v := v) h₁ h₂, hΓ, hσ => by
    rcases OrdinaryCtx.val_or_step (.assignVal v .hole) (by simp) (h₂.progress hΓ hσ) with
      ⟨w, rfl⟩ | h
    · obtain ⟨ℓ, rfl, hℓ⟩ := h₁.canonical_ref
      exact .inr ⟨_, .ordinary .hole (.assign ℓ w ((h₂.store_of_val hσ).length_eq ▸ hℓ))⟩
    · exact .inr h
  | .fail, _, _ => .inl .fail
  | .choice (e₂ := e₂) h₁ _, hΓ, hσ => by
    rcases h₁.progress hΓ hσ with h | ⟨⟨e₁', σ'⟩, h⟩
    · cases h with
      | fail => exact .inr ⟨_, .choiceFail e₂⟩
      | val v => exact .inl (.choice v e₂)
      | choice v e => exact .inr ⟨_, .choiceExpose v e e₂⟩
    · exact .inr ⟨_, .enterChoice e₂ h⟩
  | .split (f := f) (g := g) h _ _, hΓ, hσ => by
    rcases h.progress hΓ hσ with h | ⟨⟨e', σ'⟩, h⟩
    · cases h with
      | fail => exact .inr ⟨_, .ordinary .hole (.splitFail f g)⟩
      | val v => exact .inr ⟨_, .ordinary .hole (.splitValue v f g)⟩
      | choice v e => exact .inr ⟨_, .ordinary .hole (.splitChoice v e f g)⟩
    · exact .inr ⟨_, .ordinary .hole (.enterSplit f g h)⟩
  | .noRuntimeNode h, hΓ, hσ => h.progress hΓ hσ
  | .choiceSaved (σ₀ := σ₀) (e₂ := e₂) _ _ h₁ _, hΓ, hσ => by
    rcases h₁.progress hΓ hσ with h | ⟨⟨e₁', σ'⟩, h⟩
    · cases h with
      | fail => exact .inr ⟨_, .ordinary .hole (.choiceRollback σ₀ e₂)⟩
      | val v => exact .inr ⟨_, .ordinary .hole (.choiceCommitValue σ₀ v e₂)⟩
      | choice v e => exact .inr ⟨_, .ordinary .hole (.choiceCommitChoice σ₀ v e e₂)⟩
    · exact .inr ⟨_, .ordinary .hole (.insideChoice σ₀ e₂ h)⟩
  | .splitSaved (σ₀ := σ₀) (f := f) (g := g) _ _ h _ _, hΓ, hσ => by
    rcases h.progress hΓ hσ with h | ⟨⟨e', σ'⟩, h⟩
    · cases h with
      | fail => exact .inr ⟨_, .ordinary .hole (.splitRollback σ₀ f g)⟩
      | val v => exact .inr ⟨_, .ordinary .hole (.splitCommitValue σ₀ v f g)⟩
      | choice v e => exact .inr ⟨_, .ordinary .hole (.splitCommitChoice σ₀ v e f g)⟩
    · exact .inr ⟨_, .ordinary .hole (.insideSplit σ₀ f g h)⟩

theorem Config.HasType.progress {S : StoreTy} {e : Expr} {τ : Ty} {σ : Store} :
    Config.HasType [] S (e, σ) τ → IsHeadForm e ∨ ∃ c', IsReduction (e, σ) c'
  | ⟨_, he, hσ⟩ => he.progress rfl hσ

end Lot
