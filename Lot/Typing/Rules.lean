module

public import Lot.Core.Syntax
public import Lot.Core.Reduction
public import Lot.Typing.Types

@[expose] public section

namespace Lot

mutual
  inductive Expr.HasType : TyCtx → StoreTy → Expr → Ty → Option StoreTy → Prop where
    -- ## Variables
    --      Γ(x) = τ
    -- ───────────────────
    -- Γ, Σ ⊢ x : τ ⊣ none
    | var {Γ : TyCtx} {S : StoreTy} {x : Nat} {τ : Ty} :
        Γ[x]? = some τ → Expr.HasType Γ S (.var x) τ none

    -- ## Values
    -- Γ, Σ ⊢ () : unit ⊣ none
    | unit {Γ : TyCtx} {S : StoreTy} : Expr.HasType Γ S .unit .unit none
    -- Γ, Σ ⊢ n : int ⊣ none
    | int {Γ : TyCtx} {S : StoreTy} (n : Int) : Expr.HasType Γ S (.int n) .int none
    -- (Γ, x : τ₁), Σ ⊢ e : τ₂ ⊣ none
    -- ──────────────────────────────
    -- Γ, Σ ⊢ λx. e : τ₁ → τ₂ ⊣ none
    | lam {Γ : TyCtx} {S : StoreTy} {e : Expr} {τ₁ τ₂ : Ty} :
        Expr.HasType (τ₁ :: Γ) S e τ₂ none → Expr.HasType Γ S (.lam e) (.arrow τ₁ τ₂) none
    -- Γ, Σ ⊢ [] : [τ] ⊣ none
    | nil {Γ : TyCtx} {S : StoreTy} {τ : Ty} : Expr.HasType Γ S .nil (.list τ) none
    -- Γ, Σ ⊢ v : τ ⊣ none    Γ, Σ ⊢ [v₁, …, vₙ] : [τ] ⊣ none
    -- ──────────────────────────────────────────────────────
    --           Γ, Σ ⊢ [v, v₁, …, vₙ] : [τ] ⊣ none
    | tuple {Γ : TyCtx} {S : StoreTy} {v : Value} {t : Tuple} {τ : Ty} :
        Expr.HasType Γ S (.val v) τ none → Expr.HasType Γ S (.tuple t) (.list τ) none →
          Expr.HasType Γ S (.tuple (.cons v t)) (.list τ) none
    --        Σ(ℓ) = τ
    -- ───────────────────────
    -- Γ, Σ ⊢ ℓ : τ ref ⊣ none
    | loc {Γ : TyCtx} {S : StoreTy} {ℓ : Nat} {τ : Ty} :
        S[ℓ]? = some τ → Expr.HasType Γ S (.loc ℓ) (.ref τ) none

    -- ## Ordinary operations
    -- Γ, Σ ⊢ e₁ : τ₁ → τ₂ ⊣ r    Γ, Σ ⊢ e₂ : τ₁ ⊣ none
    -- ────────────────────────────────────────────────
    --              Γ, Σ ⊢ e₁ e₂ : τ₂ ⊣ r
    | appLeft {Γ : TyCtx} {S : StoreTy} {Sc : Option StoreTy} {τ₁ τ₂ : Ty} {e₁ e₂ : Expr} :
        Expr.HasType Γ S e₁ (.arrow τ₁ τ₂) Sc → Expr.HasType Γ S e₂ τ₁ none →
          Expr.HasType Γ S (.app e₁ e₂) τ₂ Sc
    -- Γ, Σ ⊢ v : τ₁ → τ₂ ⊣ none    Γ, Σ ⊢ e₂ : τ₁ ⊣ r
    -- ───────────────────────────────────────────────
    --              Γ, Σ ⊢ v e₂ : τ₂ ⊣ r
    | appRight {Γ : TyCtx} {S : StoreTy} {Sc : Option StoreTy} {τ₁ τ₂ : Ty}
        {v : Value} {e₂ : Expr} :
        Expr.HasType Γ S (.val v) (.arrow τ₁ τ₂) none → Expr.HasType Γ S e₂ τ₁ Sc →
          Expr.HasType Γ S (.app (.val v) e₂) τ₂ Sc
    -- Γ, Σ ⊢ e : τ → τ ⊣ r
    -- ────────────────────
    -- Γ, Σ ⊢ fix e : τ ⊣ r
    | fix {Γ : TyCtx} {S : StoreTy} {Sc : Option StoreTy} {e : Expr} {τ : Ty} :
        Expr.HasType Γ S e (.arrow τ τ) Sc → Expr.HasType Γ S (.fix e) τ Sc
    -- Γ, Σ ⊢ e₁ : int ⊣ r    Γ, Σ ⊢ e₂ : int ⊣ none
    -- ─────────────────────────────────────────────
    --           Γ, Σ ⊢ e₁ ⊕ e₂ : int ⊣ r
    | intOpLeft {Γ : TyCtx} {S : StoreTy} {Sc : Option StoreTy} {op : IntOp} {e₁ e₂ : Expr} :
        Expr.HasType Γ S e₁ .int Sc → Expr.HasType Γ S e₂ .int none →
          Expr.HasType Γ S (.intOp op e₁ e₂) .int Sc
    -- Γ, Σ ⊢ v : int ⊣ none    Γ, Σ ⊢ e₂ : int ⊣ r
    -- ────────────────────────────────────────────
    --           Γ, Σ ⊢ v ⊕ e₂ : int ⊣ r
    | intOpRight {Γ : TyCtx} {S : StoreTy} {Sc : Option StoreTy} {op : IntOp}
        {v : Value} {e₂ : Expr} :
        Expr.HasType Γ S (.val v) .int none → Expr.HasType Γ S e₂ .int Sc →
          Expr.HasType Γ S (.intOp op (.val v) e₂) .int Sc
    -- Γ, Σ ⊢ e₁ : [τ] ⊣ r    Γ, Σ ⊢ e₂ : int ⊣ none
    -- ─────────────────────────────────────────────
    --             Γ, Σ ⊢ e₁[e₂] : τ ⊣ r
    | indexLeft {Γ : TyCtx} {S : StoreTy} {Sc : Option StoreTy} {τ : Ty} {e₁ e₂ : Expr} :
        Expr.HasType Γ S e₁ (.list τ) Sc → Expr.HasType Γ S e₂ .int none →
          Expr.HasType Γ S (.index e₁ e₂) τ Sc
    -- Γ, Σ ⊢ v : [τ] ⊣ none    Γ, Σ ⊢ e₂ : int ⊣ r
    -- ────────────────────────────────────────────
    --             Γ, Σ ⊢ v[e₂] : τ ⊣ r
    | indexRight {Γ : TyCtx} {S : StoreTy} {Sc : Option StoreTy} {τ : Ty} {v : Value} {e₂ : Expr} :
        Expr.HasType Γ S (.val v) (.list τ) none → Expr.HasType Γ S e₂ .int Sc →
          Expr.HasType Γ S (.index (.val v) e₂) τ Sc
    -- Γ, Σ ⊢ e₁ : τ ⊣ r    Γ, Σ ⊢ e₂ : [τ] ⊣ none
    -- ───────────────────────────────────────────
    --          Γ, Σ ⊢ e₁ :: e₂ : [τ] ⊣ r
    | consLeft {Γ : TyCtx} {S : StoreTy} {Sc : Option StoreTy} {τ : Ty} {e₁ e₂ : Expr} :
        Expr.HasType Γ S e₁ τ Sc → Expr.HasType Γ S e₂ (.list τ) none →
          Expr.HasType Γ S (.cons e₁ e₂) (.list τ) Sc
    -- Γ, Σ ⊢ v : τ ⊣ none    Γ, Σ ⊢ e₂ : [τ] ⊣ r
    -- ──────────────────────────────────────────
    --          Γ, Σ ⊢ v :: e₂ : [τ] ⊣ r
    | consRight {Γ : TyCtx} {S : StoreTy} {Sc : Option StoreTy} {τ : Ty} {v : Value} {e₂ : Expr} :
        Expr.HasType Γ S (.val v) τ none → Expr.HasType Γ S e₂ (.list τ) Sc →
          Expr.HasType Γ S (.cons (.val v) e₂) (.list τ) Sc

    -- ## Ordinary operations on the store
    --     Γ, Σ ⊢ e : τ ⊣ r
    -- ────────────────────────
    -- Γ, Σ ⊢ ref e : τ ref ⊣ r
    | ref {Γ : TyCtx} {S : StoreTy} {Sc : Option StoreTy} {e : Expr} {τ : Ty} :
        Expr.HasType Γ S e τ Sc → Expr.HasType Γ S (.ref e) (.ref τ) Sc
    -- Γ, Σ ⊢ e : τ ref ⊣ r
    -- ────────────────────
    --  Γ, Σ ⊢ !e : τ ⊣ r
    | deref {Γ : TyCtx} {S : StoreTy} {Sc : Option StoreTy} {e : Expr} {τ : Ty} :
        Expr.HasType Γ S e (.ref τ) Sc → Expr.HasType Γ S (.deref e) τ Sc
    -- Γ, Σ ⊢ e₁ : τ ref ⊣ r    Γ, Σ ⊢ e₂ : τ ⊣ none
    -- ─────────────────────────────────────────────
    --          Γ, Σ ⊢ e₁ := e₂ : unit ⊣ r
    | assignLeft {Γ : TyCtx} {S : StoreTy} {Sc : Option StoreTy} {τ : Ty} {e₁ e₂ : Expr} :
        Expr.HasType Γ S e₁ (.ref τ) Sc → Expr.HasType Γ S e₂ τ none →
          Expr.HasType Γ S (.assign e₁ e₂) .unit Sc
    -- Γ, Σ ⊢ v : τ ref ⊣ none    Γ, Σ ⊢ e₂ : τ ⊣ r
    -- ────────────────────────────────────────────
    --          Γ, Σ ⊢ v := e₂ : unit ⊣ r
    | assignRight {Γ : TyCtx} {S : StoreTy} {Sc : Option StoreTy} {τ : Ty} {v : Value} {e₂ : Expr} :
        Expr.HasType Γ S (.val v) (.ref τ) none → Expr.HasType Γ S e₂ τ Sc →
          Expr.HasType Γ S (.assign (.val v) e₂) .unit Sc

    -- ## `fail`, `|` and `split` before they are entered
    -- Γ, Σ ⊢ fail : τ ⊣ none
    | fail {Γ : TyCtx} {S : StoreTy} {τ : Ty} : Expr.HasType Γ S .fail τ none
    -- Γ, Σ ⊢ e₁ : τ ⊣ none    Γ, Σ ⊢ e₂ : τ ⊣ none
    -- ────────────────────────────────────────────
    --          Γ, Σ ⊢ e₁ | e₂ : τ ⊣ none
    | choice {Γ : TyCtx} {S : StoreTy} {e₁ e₂ : Expr} {τ : Ty} :
        Expr.HasType Γ S e₁ τ none → Expr.HasType Γ S e₂ τ none →
          Expr.HasType Γ S (.choice e₁ e₂) τ none
    -- Γ, Σ ⊢ e : τ ⊣ none    Γ, Σ ⊢ f : unit → τ' ⊣ none    Γ, Σ ⊢ g : τ → (unit → τ) → τ' ⊣ none
    -- ───────────────────────────────────────────────────────────────────────────────────────────
    --                               Γ, Σ ⊢ split e f g : τ' ⊣ none
    | split {Γ : TyCtx} {S : StoreTy} {e f g : Expr} {τ τ' : Ty} :
        Expr.HasType Γ S e τ none → Expr.HasType Γ S f (.arrow .unit τ') none →
        Expr.HasType Γ S g (.arrow τ (.arrow (.arrow .unit τ) τ')) none →
          Expr.HasType Γ S (.split e f g) τ' none

    -- ## The store typing of the current store
    -- `⊣ none`: the term has no runtime node. `⊣ some Σc`: the current store is typed by Σc.
    -- `r` is either `none` or `some Σc`.
    --  Γ, Σ ⊢ e : τ ⊣ none
    -- ─────────────────────
    -- Γ, Σ ⊢ e : τ ⊣ some Σ
    | noRuntimeNode {Γ : TyCtx} {S : StoreTy} {e : Expr} {τ : Ty} :
        Expr.HasType Γ S e τ none → Expr.HasType Γ S e τ (some S)

    -- ## Runtime nodes
    -- Γ, Σ ⊢ σ₀    Σ ⊑ Σ₁    Γ, Σ₁ ⊢ e₁ : τ ⊣ some Σc    Γ, Σ ⊢ e₂ : τ ⊣ none
    -- ───────────────────────────────────────────────────────────────────────
    --                     Γ, Σ ⊢ e₁ |_σ₀ e₂ : τ ⊣ some Σc
    | choiceSaved {Γ : TyCtx} {S S₁ Sc : StoreTy} {σ₀ : Store} {e₁ e₂ : Expr} {τ : Ty} :
        Store.HasType Γ S σ₀ → S <+: S₁ → Expr.HasType Γ S₁ e₁ τ (some Sc) →
        Expr.HasType Γ S e₂ τ none →
          Expr.HasType Γ S (.choiceSaved σ₀ e₁ e₂) τ (some Sc)
    --            Γ, Σ ⊢ σ₀    Σ ⊑ Σ₁    Γ, Σ₁ ⊢ e : τ ⊣ some Σc
    -- Γ, Σ ⊢ f : unit → τ' ⊣ none    Γ, Σ ⊢ g : τ → (unit → τ) → τ' ⊣ none
    -- ────────────────────────────────────────────────────────────────────
    --                 Γ, Σ ⊢ split_σ₀ e f g : τ' ⊣ some Σc
    | splitSaved {Γ : TyCtx} {S S₁ Sc : StoreTy} {σ₀ : Store} {e f g : Expr} {τ τ' : Ty} :
        Store.HasType Γ S σ₀ → S <+: S₁ → Expr.HasType Γ S₁ e τ (some Sc) →
        Expr.HasType Γ S f (.arrow .unit τ') none →
        Expr.HasType Γ S g (.arrow τ (.arrow (.arrow .unit τ) τ')) none →
          Expr.HasType Γ S (.splitSaved σ₀ e f g) τ' (some Sc)

  inductive Store.HasType : TyCtx → StoreTy → Store → Prop where
    | intro {Γ : TyCtx} {S : StoreTy} {σ : Store} :
        σ.length = S.length →
        (∀ (ℓ : Nat) (v : Value) (τ : Ty),
          σ[ℓ]? = some v → S[ℓ]? = some τ → Expr.HasType Γ S (.val v) τ none) →
          Store.HasType Γ S σ
end

--  Γ, Σ ⊢ e : τ ⊣ some Σc    Γ, Σc ⊢ σ
--  ───────────────────────────────────
--           Γ, Σ ⊢ ⟨e, σ⟩ : τ
def Config.HasType (Γ : TyCtx) (S : StoreTy) (c : Config) (τ : Ty) : Prop :=
  ∃ Sc, Expr.HasType Γ S c.1 τ (some Sc) ∧ Store.HasType Γ Sc c.2

end Lot
