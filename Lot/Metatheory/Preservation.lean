module

public import Lot.Metatheory.Substitution

@[expose] public section

namespace Lot

/-! ## Context Lemma -/

theorem OrdinaryCtx.plug_ne_val (O : OrdinaryCtx) {e : Expr} (hv : ∀ v, e ≠ .val v) (v : Value) :
    O.plug e ≠ .val v := by
  cases O <;> simp [OrdinaryCtx.plug, hv]

/-- What the Context Lemma gives for `O[e]`: the type of `e`, its store typing, and a way to put
another term back into the hole. -/
def OrdinaryCtx.HoleTyping (Γ : TyCtx) (S : StoreTy) (O : OrdinaryCtx) (e : Expr) (τ : Ty)
    (r : Option StoreTy) : Prop :=
  ∃ τ₁ r₁, Expr.HasType Γ S e τ₁ r₁ ∧ r₁.getD S = r.getD S ∧
    ∀ {S' : StoreTy} {e' : Expr} {r' : Option StoreTy}, S <+: S' →
      Expr.HasType Γ S' e' τ₁ r' → Expr.HasType Γ S' (O.plug e') τ r'

theorem OrdinaryCtx.HoleTyping.of_hole {Γ : TyCtx} {S : StoreTy} {O : OrdinaryCtx} {x e : Expr}
    {τ : Ty} {r : Option StoreTy} (h : Expr.HasType Γ S x τ r) (heq : x = O.plug e)
    (hO : O ≠ .hole → OrdinaryCtx.HoleTyping Γ S O e τ r) : OrdinaryCtx.HoleTyping Γ S O e τ r := by
  by_cases h' : O = .hole
  · subst h'
    simp only [OrdinaryCtx.plug] at heq
    subst heq
    exact ⟨τ, r, h, rfl, fun _ h' => h'⟩
  · exact hO h'

theorem Expr.HasType.holeTyping {Γ : TyCtx} {S : StoreTy} {t : Expr} {τ : Ty}
    {r : Option StoreTy} :
    Expr.HasType Γ S t τ r → ∀ {O : OrdinaryCtx} {e : Expr}, O ≠ .hole → t = O.plug e →
      (∀ v, e ≠ .val v) → OrdinaryCtx.HoleTyping Γ S O e τ r
  | .noRuntimeNode h, _, _, hO, heq, hv => by
    obtain ⟨τ₁, r₁, h₁, hget, hput⟩ := h.holeTyping hO heq hv
    exact ⟨τ₁, r₁, h₁, hget, hput⟩
  | .appLeft h₁ h₂, O, _, hO, heq, hv => by
    cases O with
    | appFun O' _ =>
      simp only [OrdinaryCtx.plug, Expr.app.injEq] at heq
      obtain ⟨τ₁, r₁, h, hget, hput⟩ :=
        OrdinaryCtx.HoleTyping.of_hole h₁ heq.1 fun hO' => h₁.holeTyping hO' heq.1 hv
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨τ₁, r₁, h, hget, fun hS h' => .appLeft (hput hS h') (h₂.noRuntime_extend rfl hS)⟩
    | appArg v O' =>
      simp only [OrdinaryCtx.plug, Expr.app.injEq] at heq
      obtain ⟨τ₁, r₁, h, hget, hput⟩ :=
        OrdinaryCtx.HoleTyping.of_hole h₂ heq.2 fun hO' => h₂.holeTyping hO' heq.2 hv
      obtain ⟨rfl, rfl⟩ := heq
      refine ⟨τ₁, r₁, h, ?_, fun hS h' =>
        .appRight (h₁.none_of_val.noRuntime_extend rfl hS) (hput hS h')⟩
      rcases h₁.output_of_val with rfl | rfl <;> exact hget
    | _ => simp_all [OrdinaryCtx.plug]
  | .appRight h₁ h₂, O, _, hO, heq, hv => by
    cases O with
    | appFun O' _ =>
      simp only [OrdinaryCtx.plug, Expr.app.injEq] at heq
      exact absurd heq.1.symm (O'.plug_ne_val hv _)
    | appArg v O' =>
      simp only [OrdinaryCtx.plug, Expr.app.injEq, Expr.val.injEq] at heq
      obtain ⟨τ₁, r₁, h, hget, hput⟩ :=
        OrdinaryCtx.HoleTyping.of_hole h₂ heq.2 fun hO' => h₂.holeTyping hO' heq.2 hv
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨τ₁, r₁, h, hget, fun hS h' => .appRight (h₁.noRuntime_extend rfl hS) (hput hS h')⟩
    | _ => simp_all [OrdinaryCtx.plug]
  | .fix h₁, O, _, hO, heq, hv => by
    cases O with
    | fixArg O' =>
      simp only [OrdinaryCtx.plug, Expr.fix.injEq] at heq
      obtain ⟨τ₁, r₁, h, hget, hput⟩ :=
        OrdinaryCtx.HoleTyping.of_hole h₁ heq fun hO' => h₁.holeTyping hO' heq hv
      subst heq
      exact ⟨τ₁, r₁, h, hget, fun hS h' => .fix (hput hS h')⟩
    | _ => simp_all [OrdinaryCtx.plug]
  | .intOpLeft h₁ h₂, O, _, hO, heq, hv => by
    cases O with
    | intOpLeft _ O' _ =>
      simp only [OrdinaryCtx.plug, Expr.intOp.injEq] at heq
      obtain ⟨τ₁, r₁, h, hget, hput⟩ :=
        OrdinaryCtx.HoleTyping.of_hole h₁ heq.2.1 fun hO' => h₁.holeTyping hO' heq.2.1 hv
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨τ₁, r₁, h, hget, fun hS h' => .intOpLeft (hput hS h') (h₂.noRuntime_extend rfl hS)⟩
    | intOpRight _ v O' =>
      simp only [OrdinaryCtx.plug, Expr.intOp.injEq] at heq
      obtain ⟨τ₁, r₁, h, hget, hput⟩ :=
        OrdinaryCtx.HoleTyping.of_hole h₂ heq.2.2 fun hO' => h₂.holeTyping hO' heq.2.2 hv
      obtain ⟨rfl, rfl, rfl⟩ := heq
      refine ⟨τ₁, r₁, h, ?_, fun hS h' =>
        .intOpRight (h₁.none_of_val.noRuntime_extend rfl hS) (hput hS h')⟩
      rcases h₁.output_of_val with rfl | rfl <;> exact hget
    | _ => simp_all [OrdinaryCtx.plug]
  | .intOpRight h₁ h₂, O, _, hO, heq, hv => by
    cases O with
    | intOpLeft _ O' _ =>
      simp only [OrdinaryCtx.plug, Expr.intOp.injEq] at heq
      exact absurd heq.2.1.symm (O'.plug_ne_val hv _)
    | intOpRight _ v O' =>
      simp only [OrdinaryCtx.plug, Expr.intOp.injEq, Expr.val.injEq] at heq
      obtain ⟨τ₁, r₁, h, hget, hput⟩ :=
        OrdinaryCtx.HoleTyping.of_hole h₂ heq.2.2 fun hO' => h₂.holeTyping hO' heq.2.2 hv
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨τ₁, r₁, h, hget, fun hS h' =>
        .intOpRight (h₁.noRuntime_extend rfl hS) (hput hS h')⟩
    | _ => simp_all [OrdinaryCtx.plug]
  | .indexLeft h₁ h₂, O, _, hO, heq, hv => by
    cases O with
    | indexTuple O' _ =>
      simp only [OrdinaryCtx.plug, Expr.index.injEq] at heq
      obtain ⟨τ₁, r₁, h, hget, hput⟩ :=
        OrdinaryCtx.HoleTyping.of_hole h₁ heq.1 fun hO' => h₁.holeTyping hO' heq.1 hv
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨τ₁, r₁, h, hget, fun hS h' => .indexLeft (hput hS h') (h₂.noRuntime_extend rfl hS)⟩
    | indexPos v O' =>
      simp only [OrdinaryCtx.plug, Expr.index.injEq] at heq
      obtain ⟨τ₁, r₁, h, hget, hput⟩ :=
        OrdinaryCtx.HoleTyping.of_hole h₂ heq.2 fun hO' => h₂.holeTyping hO' heq.2 hv
      obtain ⟨rfl, rfl⟩ := heq
      refine ⟨τ₁, r₁, h, ?_, fun hS h' =>
        .indexRight (h₁.none_of_val.noRuntime_extend rfl hS) (hput hS h')⟩
      rcases h₁.output_of_val with rfl | rfl <;> exact hget
    | _ => simp_all [OrdinaryCtx.plug]
  | .indexRight h₁ h₂, O, _, hO, heq, hv => by
    cases O with
    | indexTuple O' _ =>
      simp only [OrdinaryCtx.plug, Expr.index.injEq] at heq
      exact absurd heq.1.symm (O'.plug_ne_val hv _)
    | indexPos v O' =>
      simp only [OrdinaryCtx.plug, Expr.index.injEq, Expr.val.injEq] at heq
      obtain ⟨τ₁, r₁, h, hget, hput⟩ :=
        OrdinaryCtx.HoleTyping.of_hole h₂ heq.2 fun hO' => h₂.holeTyping hO' heq.2 hv
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨τ₁, r₁, h, hget, fun hS h' =>
        .indexRight (h₁.noRuntime_extend rfl hS) (hput hS h')⟩
    | _ => simp_all [OrdinaryCtx.plug]
  | .consLeft h₁ h₂, O, _, hO, heq, hv => by
    cases O with
    | consHead O' _ =>
      simp only [OrdinaryCtx.plug, Expr.cons.injEq] at heq
      obtain ⟨τ₁, r₁, h, hget, hput⟩ :=
        OrdinaryCtx.HoleTyping.of_hole h₁ heq.1 fun hO' => h₁.holeTyping hO' heq.1 hv
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨τ₁, r₁, h, hget, fun hS h' => .consLeft (hput hS h') (h₂.noRuntime_extend rfl hS)⟩
    | consTail v O' =>
      simp only [OrdinaryCtx.plug, Expr.cons.injEq] at heq
      obtain ⟨τ₁, r₁, h, hget, hput⟩ :=
        OrdinaryCtx.HoleTyping.of_hole h₂ heq.2 fun hO' => h₂.holeTyping hO' heq.2 hv
      obtain ⟨rfl, rfl⟩ := heq
      refine ⟨τ₁, r₁, h, ?_, fun hS h' =>
        .consRight (h₁.none_of_val.noRuntime_extend rfl hS) (hput hS h')⟩
      rcases h₁.output_of_val with rfl | rfl <;> exact hget
    | _ => simp_all [OrdinaryCtx.plug]
  | .consRight h₁ h₂, O, _, hO, heq, hv => by
    cases O with
    | consHead O' _ =>
      simp only [OrdinaryCtx.plug, Expr.cons.injEq] at heq
      exact absurd heq.1.symm (O'.plug_ne_val hv _)
    | consTail v O' =>
      simp only [OrdinaryCtx.plug, Expr.cons.injEq, Expr.val.injEq] at heq
      obtain ⟨τ₁, r₁, h, hget, hput⟩ :=
        OrdinaryCtx.HoleTyping.of_hole h₂ heq.2 fun hO' => h₂.holeTyping hO' heq.2 hv
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨τ₁, r₁, h, hget, fun hS h' =>
        .consRight (h₁.noRuntime_extend rfl hS) (hput hS h')⟩
    | _ => simp_all [OrdinaryCtx.plug]
  | .ref h₁, O, _, hO, heq, hv => by
    cases O with
    | refArg O' =>
      simp only [OrdinaryCtx.plug, Expr.ref.injEq] at heq
      obtain ⟨τ₁, r₁, h, hget, hput⟩ :=
        OrdinaryCtx.HoleTyping.of_hole h₁ heq fun hO' => h₁.holeTyping hO' heq hv
      subst heq
      exact ⟨τ₁, r₁, h, hget, fun hS h' => .ref (hput hS h')⟩
    | _ => simp_all [OrdinaryCtx.plug]
  | .deref h₁, O, _, hO, heq, hv => by
    cases O with
    | derefArg O' =>
      simp only [OrdinaryCtx.plug, Expr.deref.injEq] at heq
      obtain ⟨τ₁, r₁, h, hget, hput⟩ :=
        OrdinaryCtx.HoleTyping.of_hole h₁ heq fun hO' => h₁.holeTyping hO' heq hv
      subst heq
      exact ⟨τ₁, r₁, h, hget, fun hS h' => .deref (hput hS h')⟩
    | _ => simp_all [OrdinaryCtx.plug]
  | .assignLeft h₁ h₂, O, _, hO, heq, hv => by
    cases O with
    | assignLoc O' _ =>
      simp only [OrdinaryCtx.plug, Expr.assign.injEq] at heq
      obtain ⟨τ₁, r₁, h, hget, hput⟩ :=
        OrdinaryCtx.HoleTyping.of_hole h₁ heq.1 fun hO' => h₁.holeTyping hO' heq.1 hv
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨τ₁, r₁, h, hget, fun hS h' =>
        .assignLeft (hput hS h') (h₂.noRuntime_extend rfl hS)⟩
    | assignVal v O' =>
      simp only [OrdinaryCtx.plug, Expr.assign.injEq] at heq
      obtain ⟨τ₁, r₁, h, hget, hput⟩ :=
        OrdinaryCtx.HoleTyping.of_hole h₂ heq.2 fun hO' => h₂.holeTyping hO' heq.2 hv
      obtain ⟨rfl, rfl⟩ := heq
      refine ⟨τ₁, r₁, h, ?_, fun hS h' =>
        .assignRight (h₁.none_of_val.noRuntime_extend rfl hS) (hput hS h')⟩
      rcases h₁.output_of_val with rfl | rfl <;> exact hget
    | _ => simp_all [OrdinaryCtx.plug]
  | .assignRight h₁ h₂, O, _, hO, heq, hv => by
    cases O with
    | assignLoc O' _ =>
      simp only [OrdinaryCtx.plug, Expr.assign.injEq] at heq
      exact absurd heq.1.symm (O'.plug_ne_val hv _)
    | assignVal v O' =>
      simp only [OrdinaryCtx.plug, Expr.assign.injEq, Expr.val.injEq] at heq
      obtain ⟨τ₁, r₁, h, hget, hput⟩ :=
        OrdinaryCtx.HoleTyping.of_hole h₂ heq.2 fun hO' => h₂.holeTyping hO' heq.2 hv
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨τ₁, r₁, h, hget, fun hS h' =>
        .assignRight (h₁.noRuntime_extend rfl hS) (hput hS h')⟩
    | _ => simp_all [OrdinaryCtx.plug]
  | .var _, O, _, hO, heq, _ | .unit, O, _, hO, heq, _ | .int _, O, _, hO, heq, _
  | .lam _, O, _, hO, heq, _ | .nil, O, _, hO, heq, _ | .tuple _ _, O, _, hO, heq, _
  | .loc _, O, _, hO, heq, _ | .fail, O, _, hO, heq, _ | .choice _ _, O, _, hO, heq, _
  | .split _ _ _, O, _, hO, heq, _ | .choiceSaved _ _ _ _, O, _, hO, heq, _
  | .splitSaved _ _ _ _ _, O, _, hO, heq, _ => by
    cases O <;> simp_all [OrdinaryCtx.plug]

-- Γ, Σ ⊢ O[e] : τ ⊣ r  and  e is not a value  ⟹  the type of e, and e can be replaced
theorem Expr.HasType.context {Γ : TyCtx} {S : StoreTy} {O : OrdinaryCtx} {e : Expr} {τ : Ty}
    {r : Option StoreTy} (h : Expr.HasType Γ S (O.plug e) τ r) (hv : ∀ v, e ≠ .val v) :
    OrdinaryCtx.HoleTyping Γ S O e τ r :=
  OrdinaryCtx.HoleTyping.of_hole h rfl fun hO => h.holeTyping hO rfl hv

/-! ## Inversion -/

theorem eq_of_output {S Sc : StoreTy} (h : some Sc = none ∨ some Sc = some S) : Sc = S := by
  simpa using h

theorem Expr.HasType.inv_choice {Γ : TyCtx} {S : StoreTy} {e₁ e₂ : Expr} {τ : Ty}
    {r : Option StoreTy} (h : Expr.HasType Γ S (.choice e₁ e₂) τ r) :
    (r = none ∨ r = some S) ∧ Expr.HasType Γ S e₁ τ none ∧ Expr.HasType Γ S e₂ τ none := by
  cases h with
  | choice h₁ h₂ => exact ⟨.inl rfl, h₁, h₂⟩
  | noRuntimeNode h =>
    cases h with
    | choice h₁ h₂ => exact ⟨.inr rfl, h₁, h₂⟩

theorem Expr.HasType.inv_split {Γ : TyCtx} {S : StoreTy} {e f g : Expr} {τ' : Ty}
    {r : Option StoreTy} (h : Expr.HasType Γ S (.split e f g) τ' r) :
    (r = none ∨ r = some S) ∧ ∃ τ, Expr.HasType Γ S e τ none ∧
      Expr.HasType Γ S f (.arrow .unit τ') none ∧
      Expr.HasType Γ S g (.arrow τ (.arrow (.arrow .unit τ) τ')) none := by
  cases h with
  | split he hf hg => exact ⟨.inl rfl, _, he, hf, hg⟩
  | noRuntimeNode h =>
    cases h with
    | split he hf hg => exact ⟨.inr rfl, _, he, hf, hg⟩

theorem Expr.HasType.inv_choiceSaved {Γ : TyCtx} {S : StoreTy} {σ₀ : Store} {e₁ e₂ : Expr}
    {τ : Ty} {r : Option StoreTy} (h : Expr.HasType Γ S (.choiceSaved σ₀ e₁ e₂) τ r) :
    ∃ S₁ Sc, r = some Sc ∧ Store.HasType Γ S σ₀ ∧ S <+: S₁ ∧
      Expr.HasType Γ S₁ e₁ τ (some Sc) ∧ Expr.HasType Γ S e₂ τ none := by
  cases h with
  | choiceSaved h₀ hS h₁ h₂ => exact ⟨_, _, rfl, h₀, hS, h₁, h₂⟩
  | noRuntimeNode h => cases h

theorem Expr.HasType.inv_splitSaved {Γ : TyCtx} {S : StoreTy} {σ₀ : Store} {e f g : Expr}
    {τ' : Ty} {r : Option StoreTy} (h : Expr.HasType Γ S (.splitSaved σ₀ e f g) τ' r) :
    ∃ S₁ Sc τ, r = some Sc ∧ Store.HasType Γ S σ₀ ∧ S <+: S₁ ∧
      Expr.HasType Γ S₁ e τ (some Sc) ∧ Expr.HasType Γ S f (.arrow .unit τ') none ∧
      Expr.HasType Γ S g (.arrow τ (.arrow (.arrow .unit τ) τ')) none := by
  cases h with
  | splitSaved h₀ hS he hf hg => exact ⟨_, _, _, rfl, h₀, hS, he, hf, hg⟩
  | noRuntimeNode h => cases h

theorem Expr.HasType.inv_app_val {Γ : TyCtx} {S : StoreTy} {v₁ v₂ : Value} {τ : Ty}
    {r : Option StoreTy} (h : Expr.HasType Γ S (.app (.val v₁) (.val v₂)) τ r) :
    (r = none ∨ r = some S) ∧ ∃ τ₁, Expr.HasType Γ S (.val v₁) (.arrow τ₁ τ) none ∧
      Expr.HasType Γ S (.val v₂) τ₁ none := by
  cases h with
  | appLeft h₁ h₂ => exact ⟨h₁.output_of_val, _, h₁.none_of_val, h₂⟩
  | appRight h₁ h₂ => exact ⟨h₂.output_of_val, _, h₁, h₂.none_of_val⟩
  | noRuntimeNode h =>
    cases h with
    | appLeft h₁ h₂ | appRight h₁ h₂ => exact ⟨.inr rfl, _, h₁, h₂⟩

theorem Expr.HasType.inv_fix_val {Γ : TyCtx} {S : StoreTy} {v : Value} {τ : Ty}
    {r : Option StoreTy} (h : Expr.HasType Γ S (.fix (.val v)) τ r) :
    (r = none ∨ r = some S) ∧ Expr.HasType Γ S (.val v) (.arrow τ τ) none := by
  cases h with
  | fix h => exact ⟨h.output_of_val, h.none_of_val⟩
  | noRuntimeNode h =>
    cases h with
    | fix h => exact ⟨.inr rfl, h⟩

theorem Expr.HasType.inv_intOp_val {Γ : TyCtx} {S : StoreTy} {op : IntOp} {v₁ v₂ : Value}
    {τ : Ty} {r : Option StoreTy} (h : Expr.HasType Γ S (.intOp op (.val v₁) (.val v₂)) τ r) :
    (r = none ∨ r = some S) ∧ τ = .int := by
  cases h with
  | intOpLeft h₁ _ => exact ⟨h₁.output_of_val, rfl⟩
  | intOpRight _ h₂ => exact ⟨h₂.output_of_val, rfl⟩
  | noRuntimeNode h =>
    cases h with
    | intOpLeft _ _ | intOpRight _ _ => exact ⟨.inr rfl, rfl⟩

theorem Expr.HasType.inv_index_val {Γ : TyCtx} {S : StoreTy} {v₁ v₂ : Value} {τ : Ty}
    {r : Option StoreTy} (h : Expr.HasType Γ S (.index (.val v₁) (.val v₂)) τ r) :
    (r = none ∨ r = some S) ∧ Expr.HasType Γ S (.val v₁) (.list τ) none := by
  cases h with
  | indexLeft h₁ _ => exact ⟨h₁.output_of_val, h₁.none_of_val⟩
  | indexRight h₁ h₂ => exact ⟨h₂.output_of_val, h₁⟩
  | noRuntimeNode h =>
    cases h with
    | indexLeft h₁ _ | indexRight h₁ _ => exact ⟨.inr rfl, h₁⟩

theorem Expr.HasType.inv_cons_val {Γ : TyCtx} {S : StoreTy} {v₁ v₂ : Value} {τ : Ty}
    {r : Option StoreTy} (h : Expr.HasType Γ S (.cons (.val v₁) (.val v₂)) τ r) :
    (r = none ∨ r = some S) ∧ ∃ τ₀, τ = .list τ₀ ∧ Expr.HasType Γ S (.val v₁) τ₀ none ∧
      Expr.HasType Γ S (.val v₂) (.list τ₀) none := by
  cases h with
  | consLeft h₁ h₂ => exact ⟨h₁.output_of_val, _, rfl, h₁.none_of_val, h₂⟩
  | consRight h₁ h₂ => exact ⟨h₂.output_of_val, _, rfl, h₁, h₂.none_of_val⟩
  | noRuntimeNode h =>
    cases h with
    | consLeft h₁ h₂ | consRight h₁ h₂ => exact ⟨.inr rfl, _, rfl, h₁, h₂⟩

theorem Expr.HasType.inv_ref_val {Γ : TyCtx} {S : StoreTy} {v : Value} {τ : Ty}
    {r : Option StoreTy} (h : Expr.HasType Γ S (.ref (.val v)) τ r) :
    (r = none ∨ r = some S) ∧ ∃ τ₀, τ = .ref τ₀ ∧ Expr.HasType Γ S (.val v) τ₀ none := by
  cases h with
  | ref h => exact ⟨h.output_of_val, _, rfl, h.none_of_val⟩
  | noRuntimeNode h =>
    cases h with
    | ref h => exact ⟨.inr rfl, _, rfl, h⟩

theorem Expr.HasType.inv_deref_val {Γ : TyCtx} {S : StoreTy} {v : Value} {τ : Ty}
    {r : Option StoreTy} (h : Expr.HasType Γ S (.deref (.val v)) τ r) :
    (r = none ∨ r = some S) ∧ Expr.HasType Γ S (.val v) (.ref τ) none := by
  cases h with
  | deref h => exact ⟨h.output_of_val, h.none_of_val⟩
  | noRuntimeNode h =>
    cases h with
    | deref h => exact ⟨.inr rfl, h⟩

theorem Expr.HasType.inv_assign_val {Γ : TyCtx} {S : StoreTy} {v₁ v₂ : Value} {τ : Ty}
    {r : Option StoreTy} (h : Expr.HasType Γ S (.assign (.val v₁) (.val v₂)) τ r) :
    (r = none ∨ r = some S) ∧ τ = .unit ∧ ∃ τ₀, Expr.HasType Γ S (.val v₁) (.ref τ₀) none ∧
      Expr.HasType Γ S (.val v₂) τ₀ none := by
  cases h with
  | assignLeft h₁ h₂ => exact ⟨h₁.output_of_val, rfl, _, h₁.none_of_val, h₂⟩
  | assignRight h₁ h₂ => exact ⟨h₂.output_of_val, rfl, _, h₁, h₂.none_of_val⟩
  | noRuntimeNode h =>
    cases h with
    | assignLeft h₁ h₂ | assignRight h₁ h₂ => exact ⟨.inr rfl, rfl, _, h₁, h₂⟩

theorem Expr.HasType.inv_lam {Γ : TyCtx} {S : StoreTy} {e : Expr} {τ₁ τ₂ : Ty}
    (h : Expr.HasType Γ S (.lam e) (.arrow τ₁ τ₂) none) : Expr.HasType (τ₁ :: Γ) S e τ₂ none := by
  cases h with
  | lam h => exact h

theorem Expr.HasType.inv_loc {Γ : TyCtx} {S : StoreTy} {ℓ : Nat} {τ : Ty}
    (h : Expr.HasType Γ S (.loc ℓ) (.ref τ) none) : S[ℓ]? = some τ := by
  cases h with
  | loc h => exact h

/-! ## Results of redexes -/

theorem IntOp.eval_hasType {Γ : TyCtx} {S : StoreTy} (op : IntOp) (n₁ n₂ : Int) :
    Expr.HasType Γ S (op.eval n₁ n₂) .int none := by
  cases op <;> simp only [IntOp.eval] <;> (try split) <;> first | exact .int _ | exact .fail

theorem Tuple.get_hasType {Γ : TyCtx} {S : StoreTy} {τ : Ty} :
    ∀ {t : Tuple} (n : Int), Expr.HasType Γ S (.tuple t) (.list τ) none →
      Expr.HasType Γ S (t.get n) τ none
  | .nil, _, _ => .fail
  | .cons _ t, n, h => by
    cases h with
    | tuple h₁ h₂ =>
      simp only [Tuple.get]
      split
      · exact h₁
      · exact Tuple.get_hasType (t := t) (n - 1) h₂

theorem IsLocalReduction.not_val {e : Expr} {σ : Store} {c : Config}
    (h : IsLocalReduction (e, σ) c) (v : Value) : e ≠ .val v := by
  intro hv
  subst hv
  cases h

/-! ## Preservation -/

theorem Config.HasType.intro {Γ : TyCtx} {S Sc : StoreTy} {e : Expr} {σ : Store} {τ : Ty}
    (h : Expr.HasType Γ S e τ (some Sc)) (hσ : Store.HasType Γ Sc σ) :
    Config.HasType Γ S (e, σ) τ :=
  Exists.intro Sc ⟨h, hσ⟩

mutual
  theorem IsLocalReduction.preserves {c c' : Config} :
      IsLocalReduction c c' → ∀ (Γ : TyCtx) (S : StoreTy) (τ : Ty), Config.HasType Γ S c τ →
        ∃ S', S <+: S' ∧ Config.HasType Γ S' c' τ
    | .beta _ _, _, S, _, hc => by
      obtain ⟨Sc, h, hσ⟩ := hc
      obtain ⟨hr, _, hf, hv⟩ := h.inv_app_val
      obtain rfl := eq_of_output hr
      exact ⟨Sc, List.prefix_refl _, .intro (.noRuntimeNode (hf.inv_lam.betaReduce hv)) hσ⟩
    | .fixUnfold _, _, S, _, hc => by
      obtain ⟨Sc, h, hσ⟩ := hc
      obtain ⟨hr, hf⟩ := h.inv_fix_val
      obtain rfl := eq_of_output hr
      exact ⟨Sc, List.prefix_refl _,
        .intro (.noRuntimeNode (hf.inv_lam.betaReduce (.fix hf))) hσ⟩
    | .intOpEval op n₁ n₂, _, S, _, hc => by
      obtain ⟨Sc, h, hσ⟩ := hc
      obtain ⟨hr, rfl⟩ := h.inv_intOp_val
      obtain rfl := eq_of_output hr
      exact ⟨Sc, List.prefix_refl _, .intro (.noRuntimeNode (op.eval_hasType n₁ n₂)) hσ⟩
    | .indexEval _ n, _, S, _, hc => by
      obtain ⟨Sc, h, hσ⟩ := hc
      obtain ⟨hr, ht⟩ := h.inv_index_val
      obtain rfl := eq_of_output hr
      exact ⟨Sc, List.prefix_refl _, .intro (.noRuntimeNode (Tuple.get_hasType n ht)) hσ⟩
    | .consTuple _ _, _, S, _, hc => by
      obtain ⟨Sc, h, hσ⟩ := hc
      obtain ⟨hr, _, rfl, h₁, h₂⟩ := h.inv_cons_val
      obtain rfl := eq_of_output hr
      exact ⟨Sc, List.prefix_refl _, .intro (.noRuntimeNode (.tuple h₁ h₂)) hσ⟩
    | .alloc (σ := σ) _, _, S, _, hc => by
      obtain ⟨Sc, h, hσ⟩ := hc
      obtain ⟨hr, τ₀, rfl, hv⟩ := h.inv_ref_val
      obtain rfl := eq_of_output hr
      have hℓ : (Sc ++ [τ₀])[σ.length]? = some τ₀ := by
        rw [hσ.length_eq]
        simp
      exact ⟨Sc ++ [τ₀], List.prefix_append _ _,
        .intro (.noRuntimeNode (.loc hℓ)) (hσ.append hv)⟩
    | .deref ℓ v hget, _, S, _, hc => by
      obtain ⟨Sc, h, hσ⟩ := hc
      obtain ⟨hr, hℓ⟩ := h.inv_deref_val
      obtain rfl := eq_of_output hr
      cases hσ with
      | intro hlen hvals =>
        exact ⟨Sc, List.prefix_refl _,
          .intro (.noRuntimeNode (hvals ℓ v _ hget hℓ.inv_loc)) (.intro hlen hvals)⟩
    | .assign ℓ v _, _, S, _, hc => by
      obtain ⟨Sc, h, hσ⟩ := hc
      obtain ⟨hr, rfl, _, hℓ, hv⟩ := h.inv_assign_val
      obtain rfl := eq_of_output hr
      exact ⟨Sc, List.prefix_refl _, .intro (.noRuntimeNode .unit) (hσ.set hℓ.inv_loc hv)⟩
    | .splitFail _ _, _, S, _, hc => by
      obtain ⟨Sc, h, hσ⟩ := hc
      obtain ⟨hr, _, _, hf, _⟩ := h.inv_split
      obtain rfl := eq_of_output hr
      exact ⟨Sc, List.prefix_refl _, .intro (.noRuntimeNode (.appLeft hf .unit)) hσ⟩
    | .splitValue _ _ _, _, S, _, hc => by
      obtain ⟨Sc, h, hσ⟩ := hc
      obtain ⟨hr, _, hv, _, hg⟩ := h.inv_split
      obtain rfl := eq_of_output hr
      exact ⟨Sc, List.prefix_refl _,
        .intro (.noRuntimeNode (.appLeft (.appLeft hg hv) (Expr.HasType.fail.delay .unit))) hσ⟩
    | .splitChoice _ _ _ _, _, S, _, hc => by
      obtain ⟨Sc, h, hσ⟩ := hc
      obtain ⟨hr, _, hc, _, hg⟩ := h.inv_split
      obtain rfl := eq_of_output hr
      obtain ⟨_, hv, he⟩ := hc.inv_choice
      exact ⟨Sc, List.prefix_refl _,
        .intro (.noRuntimeNode (.appLeft (.appLeft hg hv) (he.delay .unit))) hσ⟩
    | .enterSplit _ _ h, Γ, S, _, hc => by
      obtain ⟨Sc, h', hσ⟩ := hc
      obtain ⟨hr, τ, he, hf, hg⟩ := h'.inv_split
      obtain rfl := eq_of_output hr
      obtain ⟨S₁, hS₁, Sc', he', hσ'⟩ := h.preserves Γ Sc τ (.intro (.noRuntimeNode he) hσ)
      exact ⟨Sc, List.prefix_refl _, .intro (.splitSaved hσ hS₁ he' hf hg) hσ'⟩
    | .insideSplit _ _ _ h, Γ, S, _, hc => by
      obtain ⟨Sc, h', hσ⟩ := hc
      obtain ⟨S₁, Sc₁, τ, hr, h₀, hS, he, hf, hg⟩ := h'.inv_splitSaved
      cases hr
      obtain ⟨S₁', hS₁', Sc', he', hσ'⟩ := h.preserves Γ S₁ τ (.intro he hσ)
      exact ⟨S, List.prefix_refl _, .intro (.splitSaved h₀ (hS.trans hS₁') he' hf hg) hσ'⟩
    | .splitCommitValue _ _ _ _, _, S, _, hc => by
      obtain ⟨Sc, h', hσ⟩ := hc
      obtain ⟨S₁, Sc₁, _, hr, _, hS, he, hf, hg⟩ := h'.inv_splitSaved
      cases hr
      obtain rfl := eq_of_output he.output_of_val
      exact ⟨Sc, hS, .intro (.noRuntimeNode (.split he.none_of_val
        (hf.noRuntime_extend rfl hS) (hg.noRuntime_extend rfl hS))) hσ⟩
    | .splitCommitChoice _ _ _ _ _, _, S, _, hc => by
      obtain ⟨Sc, h', hσ⟩ := hc
      obtain ⟨S₁, Sc₁, _, hr, _, hS, he, hf, hg⟩ := h'.inv_splitSaved
      cases hr
      obtain ⟨hr', hv, he'⟩ := he.inv_choice
      obtain rfl := eq_of_output hr'
      exact ⟨Sc, hS, .intro (.noRuntimeNode (.split (.choice hv he')
        (hf.noRuntime_extend rfl hS) (hg.noRuntime_extend rfl hS))) hσ⟩
    | .splitRollback _ _ _, _, S, _, hc => by
      obtain ⟨Sc, h', _⟩ := hc
      obtain ⟨_, _, _, _, h₀, _, _, hf, hg⟩ := h'.inv_splitSaved
      exact ⟨S, List.prefix_refl _, .intro (.noRuntimeNode (.split .fail hf hg)) h₀⟩
    | .insideChoice _ _ h, Γ, S, τ, hc => by
      obtain ⟨Sc, h', hσ⟩ := hc
      obtain ⟨S₁, Sc₁, hr, h₀, hS, he₁, he₂⟩ := h'.inv_choiceSaved
      cases hr
      obtain ⟨S₁', hS₁', Sc', he₁', hσ'⟩ := h.preserves Γ S₁ τ (.intro he₁ hσ)
      exact ⟨S, List.prefix_refl _, .intro (.choiceSaved h₀ (hS.trans hS₁') he₁' he₂) hσ'⟩
    | .choiceCommitValue _ _ _, _, S, _, hc => by
      obtain ⟨Sc, h', hσ⟩ := hc
      obtain ⟨S₁, Sc₁, hr, _, hS, he₁, he₂⟩ := h'.inv_choiceSaved
      cases hr
      obtain rfl := eq_of_output he₁.output_of_val
      exact ⟨Sc, hS,
        .intro (.noRuntimeNode (.choice he₁.none_of_val (he₂.noRuntime_extend rfl hS))) hσ⟩
    | .choiceCommitChoice _ _ _ _, _, S, _, hc => by
      obtain ⟨Sc, h', hσ⟩ := hc
      obtain ⟨S₁, Sc₁, hr, _, hS, he₁, he₂⟩ := h'.inv_choiceSaved
      cases hr
      obtain ⟨hr', hv, he⟩ := he₁.inv_choice
      obtain rfl := eq_of_output hr'
      exact ⟨Sc, hS,
        .intro (.noRuntimeNode (.choice (.choice hv he) (he₂.noRuntime_extend rfl hS))) hσ⟩
    | .choiceRollback _ _, _, S, _, hc => by
      obtain ⟨Sc, h', _⟩ := hc
      obtain ⟨_, _, _, h₀, _, _, he₂⟩ := h'.inv_choiceSaved
      exact ⟨S, List.prefix_refl _, .intro (.noRuntimeNode (.choice .fail he₂)) h₀⟩

  theorem IsReduction.preserves {c c' : Config} :
      IsReduction c c' → ∀ (Γ : TyCtx) (S : StoreTy) (τ : Ty), Config.HasType Γ S c τ →
        ∃ S', S <+: S' ∧ Config.HasType Γ S' c' τ
    | .ordinary (e := e) (σ := σ) _ h, Γ, S, _, hc => by
      obtain ⟨Sc, h', hσ⟩ := hc
      obtain ⟨τ₁, r₁, he, hget, hput⟩ := h'.context h.not_val
      have hc₁ : Config.HasType Γ S (e, σ) τ₁ := by
        cases r₁ with
        | none =>
          simp only [Option.getD] at hget
          subst hget
          exact .intro (.noRuntimeNode he) hσ
        | some Sc₁ =>
          simp only [Option.getD] at hget
          subst hget
          exact .intro he hσ
      obtain ⟨S₁, hS₁, Sc', he', hσ'⟩ := h.preserves Γ S τ₁ hc₁
      exact ⟨S₁, hS₁, .intro (hput hS₁ he') hσ'⟩
    | .ordinaryFail _ _, _, _, _, hc => by
      obtain ⟨Sc, h', hσ⟩ := hc
      exact ⟨Sc, h'.outer_prefix rfl, .intro (.noRuntimeNode .fail) hσ⟩
    | .ordinaryChoice _ _ _ _, _, S, _, hc => by
      obtain ⟨Sc, h', hσ⟩ := hc
      obtain ⟨_, _, hc, _, hput⟩ := h'.context (by simp)
      obtain ⟨_, h₁, h₂⟩ := hc.inv_choice
      have hS := h'.outer_prefix rfl
      have hd := Expr.HasType.choice (hput (List.prefix_refl S) h₁) (hput (List.prefix_refl S) h₂)
      exact ⟨Sc, hS, .intro (.noRuntimeNode (hd.noRuntime_extend rfl hS)) hσ⟩
    | .choiceFail _, _, S, _, hc => by
      obtain ⟨Sc, h', hσ⟩ := hc
      obtain ⟨hr, _, h₂⟩ := h'.inv_choice
      obtain rfl := eq_of_output hr
      exact ⟨Sc, List.prefix_refl _, .intro (.noRuntimeNode h₂) hσ⟩
    | .choiceExpose _ _ _, _, S, _, hc => by
      obtain ⟨Sc, h', hσ⟩ := hc
      obtain ⟨hr, h₁, h₂⟩ := h'.inv_choice
      obtain rfl := eq_of_output hr
      obtain ⟨_, hv, he₁⟩ := h₁.inv_choice
      exact ⟨Sc, List.prefix_refl _, .intro (.noRuntimeNode (.choice hv (.choice he₁ h₂))) hσ⟩
    | .enterChoice _ h, Γ, S, τ, hc => by
      obtain ⟨Sc, h', hσ⟩ := hc
      obtain ⟨hr, h₁, h₂⟩ := h'.inv_choice
      obtain rfl := eq_of_output hr
      obtain ⟨S₁, hS₁, Sc', he₁', hσ'⟩ := h.preserves Γ Sc τ (.intro (.noRuntimeNode h₁) hσ)
      exact ⟨Sc, List.prefix_refl _, .intro (.choiceSaved hσ hS₁ he₁' h₂) hσ'⟩
end

theorem Config.HasType.preservation {Γ : TyCtx} {S : StoreTy} {e e' : Expr} {τ : Ty}
    {σ σ' : Store} (hc : Config.HasType Γ S (e, σ) τ) (h : IsReduction (e, σ) (e', σ')) :
    ∃ S', S <+: S' ∧ Config.HasType Γ S' (e', σ') τ :=
  h.preserves Γ S τ hc

end Lot
