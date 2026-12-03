module

public import Lot.Core.Syntax
public import Lot.Typing.Types
public import Mathlib.Data.List.Forall2

@[expose] public section

namespace Lot

inductive HasType (S : StoreTy) : TyCtx → Expr → Ty → Prop where
  -- ## Variables
  --   Γ(x) = τ
  -- ────────────
  -- Γ, Σ ⊢ x : τ
  | var {Γ : TyCtx} {x : Nat} {τ : Ty} : Γ[x]? = some τ → HasType S Γ (.var x) τ

  -- ## Values
  -- Γ, Σ ⊢ () : unit
  | unit {Γ : TyCtx} : HasType S Γ .unit .unit
  -- Γ, Σ ⊢ n : int
  | int {Γ : TyCtx} (n : Int) : HasType S Γ (.int n) .int
  --   Γ, x : τ₁, Σ ⊢ e : τ₂
  -- ─────────────────────────
  -- Γ, Σ ⊢ λx. e : τ₁ → τ₂
  | lam {Γ : TyCtx} {e : Expr} {τ₁ τ₂ : Ty} :
      HasType S (τ₁ :: Γ) e τ₂ → HasType S Γ (.lam e) (.arrow τ₁ τ₂)
  -- Γ, Σ ⊢ [] : [τ]
  | nil {Γ : TyCtx} {τ : Ty} : HasType S Γ .nil (.list τ)
  -- Γ, Σ ⊢ v : τ   Γ, Σ ⊢ [v₁, …, vₙ] : [τ]
  -- ───────────────────────────────────────
  --       Γ, Σ ⊢ [v, v₁, …, vₙ] : [τ]
  | tuple {Γ : TyCtx} {v : Value} {t : Tuple} {τ : Ty} :
      HasType S Γ (.val v) τ → HasType S Γ (.tuple t) (.list τ) →
        HasType S Γ (.tuple (.cons v t)) (.list τ)
  --    Σ(ℓ) = τ
  -- ────────────────
  -- Γ, Σ ⊢ ℓ : τ ref
  | loc {Γ : TyCtx} {ℓ : Nat} {τ : Ty} : S[ℓ]? = some τ → HasType S Γ (.loc ℓ) (.ref τ)

  -- ## Ordinary operations
  -- Γ, Σ ⊢ e₁ : τ₁ → τ₂   Γ, Σ ⊢ e₂ : τ₁
  -- ─────────────────────────────────────
  --          Γ, Σ ⊢ e₁ e₂ : τ₂
  | app {Γ : TyCtx} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty} :
      HasType S Γ e₁ (.arrow τ₁ τ₂) → HasType S Γ e₂ τ₁ → HasType S Γ (.app e₁ e₂) τ₂
  -- Γ, Σ ⊢ e : τ → τ
  -- ────────────────
  -- Γ, Σ ⊢ fix e : τ
  | fix {Γ : TyCtx} {e : Expr} {τ : Ty} :
      HasType S Γ e (.arrow τ τ) → HasType S Γ (.fix e) τ
  -- Γ, Σ ⊢ e₁ : int   Γ, Σ ⊢ e₂ : int
  -- ─────────────────────────────────
  --       Γ, Σ ⊢ e₁ ⊕ e₂ : int
  | intOp {Γ : TyCtx} {op : IntOp} {e₁ e₂ : Expr} :
      HasType S Γ e₁ .int → HasType S Γ e₂ .int → HasType S Γ (.intOp op e₁ e₂) .int
  -- Γ, Σ ⊢ e₁ : [τ]   Γ, Σ ⊢ e₂ : int
  -- ─────────────────────────────────
  --         Γ, Σ ⊢ e₁[e₂] : τ
  | index {Γ : TyCtx} {e₁ e₂ : Expr} {τ : Ty} :
      HasType S Γ e₁ (.list τ) → HasType S Γ e₂ .int → HasType S Γ (.index e₁ e₂) τ
  -- Γ, Σ ⊢ e₁ : τ   Γ, Σ ⊢ e₂ : [τ]
  -- ───────────────────────────────
  --      Γ, Σ ⊢ e₁ :: e₂ : [τ]
  | cons {Γ : TyCtx} {e₁ e₂ : Expr} {τ : Ty} :
      HasType S Γ e₁ τ → HasType S Γ e₂ (.list τ) → HasType S Γ (.cons e₁ e₂) (.list τ)

  -- ## Ordinary operations on the store
  --     Γ, Σ ⊢ e : τ
  -- ────────────────────
  -- Γ, Σ ⊢ ref e : τ ref
  | ref {Γ : TyCtx} {e : Expr} {τ : Ty} : HasType S Γ e τ → HasType S Γ (.ref e) (.ref τ)
  -- Γ, Σ ⊢ e : τ ref
  -- ────────────────
  --  Γ, Σ ⊢ !e : τ
  | deref {Γ : TyCtx} {e : Expr} {τ : Ty} : HasType S Γ e (.ref τ) → HasType S Γ (.deref e) τ
  -- Γ, Σ ⊢ e₁ : τ ref   Γ, Σ ⊢ e₂ : τ
  -- ─────────────────────────────────
  --      Γ, Σ ⊢ e₁ := e₂ : unit
  | assign {Γ : TyCtx} {e₁ e₂ : Expr} {τ : Ty} :
      HasType S Γ e₁ (.ref τ) → HasType S Γ e₂ τ → HasType S Γ (.assign e₁ e₂) .unit

  -- ## `fail`, `|` and `split`
  -- Γ, Σ ⊢ fail : τ
  | fail {Γ : TyCtx} {τ : Ty} : HasType S Γ .fail τ
  -- Γ, Σ ⊢ e₁ : τ   Γ, Σ ⊢ e₂ : τ
  -- ─────────────────────────────
  --      Γ, Σ ⊢ e₁ | e₂ : τ
  | choice {Γ : TyCtx} {e₁ e₂ : Expr} {τ : Ty} :
      HasType S Γ e₁ τ → HasType S Γ e₂ τ → HasType S Γ (.choice e₁ e₂) τ
  -- Γ, Σ ⊢ e : τ   Γ, Σ ⊢ f : unit → τ'   Γ, Σ ⊢ g : τ → (unit → τ) → τ'
  -- ────────────────────────────────────────────────────────────────────
  --                      Γ, Σ ⊢ split e f g : τ'
  | split {Γ : TyCtx} {e f g : Expr} {τ τ' : Ty} :
      HasType S Γ e τ → HasType S Γ f (.arrow .unit τ') →
        HasType S Γ g (.arrow τ (.arrow (.arrow .unit τ) τ')) → HasType S Γ (.split e f g) τ'

/-- `Σ ⊢ σ`: the value at each location of `σ` has the type that `Σ` gives to that location. -/
def Store.HasType (σ : Store) (S : StoreTy) : Prop :=
  List.Forall₂ (fun v τ => Lot.HasType S [] (.val v) τ) σ S

end Lot
