module

public import Lot.Core.DeBruijn
public import Lot.Core.Contexts
public import Mathlib.Logic.Relation

@[expose] public section

namespace Lot

def Expr.betaReduce (body arg : Expr) : Expr :=
  (body.subst 0 (arg.shift 1 0)).shift (-1) 0

def IntOp.eval (op : IntOp) (a b : Int) : Expr :=
  match op with
  | .add => .int (a + b)
  | .sub => .int (a - b)
  | .mul => .int (a * b)
  | .eq => if a = b then .int a else .fail
  | .ne => if a ≠ b then .int a else .fail
  | .lt => if a < b then .int a else .fail
  | .le => if a ≤ b then .int a else .fail
  | .gt => if a > b then .int a else .fail
  | .ge => if a ≥ b then .int a else .fail

def Tuple.get : Tuple → Int → Expr
  | .nil, _ => .fail
  | .cons v t, n => if n = 0 then .val v else t.get (n - 1)

abbrev Config := Expr × Store

/-!
`O` waits for a value. What happens depends on what it waits for:

* a value `v`: the operations in `O` go on with `v`;
* `fail`: there is no value, so `O` is dropped;
* `e₁ | e₂`: `O` is to be done with the values of both, so each gets a copy;
* anything else: it takes a step itself, and `O` goes on waiting.
-/

mutual
  /-- An expression takes a step itself, and the `O` waiting for it goes on waiting. -/
  inductive IsLocalReduction : Config → Config → Prop where
    -- ## Ordinary operations
    -- ⟨(λx. e) v, σ⟩ →ₗ ⟨e{v/x}, σ⟩
    | beta (e : Expr) (v : Value) {σ : Store} :
        IsLocalReduction (.app (.lam e) (.val v), σ) (e.betaReduce (.val v), σ)
    -- ⟨fix (λx. e), σ⟩ →ₗ ⟨e{fix (λx. e)/x}, σ⟩
    | fixUnfold (e : Expr) {σ : Store} :
        IsLocalReduction (.fix (.lam e), σ) (e.betaReduce (.fix (.lam e)), σ)
    -- ⟨n₁ ⊕ n₂, σ⟩ →ₗ ⟨n, σ⟩   (n = n₁ ⊕ n₂; a failed comparison gives fail)
    | intOpEval (op : IntOp) (n₁ n₂ : Int) {σ : Store} :
        IsLocalReduction (.intOp op (.int n₁) (.int n₂), σ) (op.eval n₁ n₂, σ)
    -- ⟨t[n], σ⟩ →ₗ ⟨v, σ⟩   (v is at position n of t; fail if there is none)
    | indexEval (t : Tuple) (n : Int) {σ : Store} :
        IsLocalReduction (.index (.tuple t) (.int n), σ) (t.get n, σ)
    -- ⟨v :: [v₁, …, vₙ], σ⟩ →ₗ ⟨[v, v₁, …, vₙ], σ⟩
    | consTuple (v : Value) (t : Tuple) {σ : Store} :
        IsLocalReduction (.cons (.val v) (.tuple t), σ) (.tuple (.cons v t), σ)

    -- ## Ordinary operations on the store
    -- ⟨ref v, σ⟩ →ₗ ⟨ℓ, σ ++ [v]⟩   (ℓ = |σ|)
    -- The new location is always `|σ|`. This fixes the allocator, which is harmless as long as no
    -- theorem runs a program in a larger store (as the frame rule of separation logic would).
    | alloc (v : Value) {σ : Store} :
        IsLocalReduction (.ref (.val v), σ) (.loc σ.length, σ ++ [v])
    -- ⟨!ℓ, σ⟩ →ₗ ⟨v, σ⟩   (σ(ℓ) = v)
    | deref (ℓ : Nat) (v : Value) {σ : Store} (h : σ[ℓ]? = some v) :
        IsLocalReduction (.deref (.loc ℓ), σ) (.val v, σ)
    -- ⟨ℓ := v, σ⟩ →ₗ ⟨(), σ[ℓ ↦ v]⟩   (ℓ < |σ|)
    | assign (ℓ : Nat) (v : Value) {σ : Store} (h : ℓ < σ.length) :
        IsLocalReduction (.assign (.loc ℓ) (.val v), σ) (.unit, σ.set ℓ v)

    -- ## `split`: the first operand is final
    -- ⟨split fail f g, σ⟩ →ₗ ⟨f (), σ⟩
    | splitFail (f g : Expr) {σ : Store} : IsLocalReduction (.split .fail f g, σ) (f.force, σ)
    -- ⟨split v f g, σ⟩ →ₗ ⟨g v (λ_. fail), σ⟩
    | splitValue (v : Value) (f g : Expr) {σ : Store} :
        IsLocalReduction (.split (.val v) f g, σ) (.app (.app g (.val v)) Expr.fail.delay, σ)
    -- ⟨split (v | e) f g, σ⟩ →ₗ ⟨g v (λ_. e), σ⟩
    | splitChoice (v : Value) (e f g : Expr) {σ : Store} :
        IsLocalReduction (.split (.choice (.val v) e) f g, σ) (.app (.app g (.val v)) e.delay, σ)

    -- ## `split`: the first operand takes a step
    -- The first step records the store.
    --        ⟨e, σ⟩ → ⟨e', σ'⟩
    -- ─────────────────────────────────────────
    -- ⟨split e f g, σ⟩ →ₗ ⟨split⟨σ⟩ e' f g, σ'⟩
    | enterSplit (f g : Expr) {e e' : Expr} {σ σ' : Store} :
        IsReduction (e, σ) (e', σ') →
          IsLocalReduction (.split e f g, σ) (.splitSaved σ e' f g, σ')
    --               ⟨e, σ⟩ → ⟨e', σ'⟩
    -- ──────────────────────────────────────────────
    -- ⟨split⟨σ₀⟩ e f g, σ⟩ →ₗ ⟨split⟨σ₀⟩ e' f g, σ'⟩
    | insideSplit (σ₀ : Store) (f g : Expr) {e e' : Expr} {σ σ' : Store} :
        IsReduction (e, σ) (e', σ') →
          IsLocalReduction (.splitSaved σ₀ e f g, σ) (.splitSaved σ₀ e' f g, σ')

    -- ## `split`: the first operand has ended (commit or rollback)
    -- ⟨split⟨σ₀⟩ v f g, σ⟩ →ₗ ⟨split v f g, σ⟩
    | splitCommitValue (σ₀ : Store) (v : Value) (f g : Expr) {σ : Store} :
        IsLocalReduction (.splitSaved σ₀ (.val v) f g, σ) (.split (.val v) f g, σ)
    -- ⟨split⟨σ₀⟩ (v | e) f g, σ⟩ →ₗ ⟨split (v | e) f g, σ⟩
    | splitCommitChoice (σ₀ : Store) (v : Value) (e f g : Expr) {σ : Store} :
        IsLocalReduction (.splitSaved σ₀ (.choice (.val v) e) f g, σ)
          (.split (.choice (.val v) e) f g, σ)
    -- ⟨split⟨σ₀⟩ fail f g, σ⟩ →ₗ ⟨split fail f g, σ₀⟩
    | splitRollback (σ₀ : Store) (f g : Expr) {σ : Store} :
        IsLocalReduction (.splitSaved σ₀ .fail f g, σ) (.split .fail f g, σ₀)

  /-- `O` takes a step together with what it waits for. -/
  inductive IsReduction : Config → Config → Prop where
    -- ## `O` waits while an expression takes a step itself
    --   ⟨e, σ⟩ →ₗ ⟨e', σ'⟩
    -- ───────────────────────
    -- ⟨O[e], σ⟩ → ⟨O[e'], σ'⟩
    | ordinary (O : OrdinaryCtx) {e e' : Expr} {σ σ' : Store} :
        IsLocalReduction (e, σ) (e', σ') → IsReduction (O.plug e, σ) (O.plug e', σ')

    -- ## `O` waits for `fail` or for a choice
    -- ⟨O[fail], σ⟩ → ⟨fail, σ⟩   (O ≠ [·])
    | ordinaryFail (O : OrdinaryCtx) (hO : O ≠ .hole) {σ : Store} :
        IsReduction (O.plug .fail, σ) (.fail, σ)
    -- ⟨O[e₁ | e₂], σ⟩ → ⟨O[e₁] | O[e₂], σ⟩   (O ≠ [·])
    | ordinaryChoice (O : OrdinaryCtx) (hO : O ≠ .hole) (e₁ e₂ : Expr) {σ : Store} :
        IsReduction (O.plug (.choice e₁ e₂), σ) (.choice (O.plug e₁) (O.plug e₂), σ)

    -- ## `|` in `O = [·]`: the left operand is final
    -- ⟨fail | e, σ⟩ → ⟨e, σ⟩
    | choiceFail (e : Expr) {σ : Store} : IsReduction (.choice .fail e, σ) (e, σ)
    -- ⟨(v | a) | b, σ⟩ → ⟨v | (a | b), σ⟩
    | choiceExpose (v : Value) (a b : Expr) {σ : Store} :
        IsReduction (.choice (.choice (.val v) a) b, σ) (.choice (.val v) (.choice a b), σ)

    -- ## `|` in `O = [·]`: the left operand takes a step
    -- The first step records the store.
    --      ⟨e, σ⟩ → ⟨e', σ'⟩
    -- ────────────────────────────
    -- ⟨e | b, σ⟩ → ⟨e' |⟨σ⟩ b, σ'⟩
    | enterChoice (b : Expr) {e e' : Expr} {σ σ' : Store} :
        IsReduction (e, σ) (e', σ') →
          IsReduction (.choice e b, σ) (.choiceSaved σ e' b, σ')
    --         ⟨e, σ⟩ → ⟨e', σ'⟩
    -- ─────────────────────────────────
    -- ⟨e |⟨σ₀⟩ b, σ⟩ → ⟨e' |⟨σ₀⟩ b, σ'⟩
    | insideChoice (σ₀ : Store) (b : Expr) {e e' : Expr} {σ σ' : Store} :
        IsReduction (e, σ) (e', σ') →
          IsReduction (.choiceSaved σ₀ e b, σ) (.choiceSaved σ₀ e' b, σ')

    -- ## `|` in `O = [·]`: the left operand has ended (commit or rollback)
    -- ⟨v |⟨σ₀⟩ b, σ⟩ → ⟨v | b, σ⟩
    | choiceCommitValue (σ₀ : Store) (v : Value) (b : Expr) {σ : Store} :
        IsReduction (.choiceSaved σ₀ (.val v) b, σ) (.choice (.val v) b, σ)
    -- ⟨(v | e) |⟨σ₀⟩ b, σ⟩ → ⟨(v | e) | b, σ⟩
    | choiceCommitChoice (σ₀ : Store) (v : Value) (e b : Expr) {σ : Store} :
        IsReduction (.choiceSaved σ₀ (.choice (.val v) e) b, σ)
          (.choice (.choice (.val v) e) b, σ)
    -- ⟨fail |⟨σ₀⟩ b, σ⟩ → ⟨fail | b, σ₀⟩
    | choiceRollback (σ₀ : Store) (b : Expr) {σ : Store} :
        IsReduction (.choiceSaved σ₀ .fail b, σ) (.choice .fail b, σ₀)
end

abbrev IsMultiReduction := Relation.ReflTransGen IsReduction

def Evaluates (c r : Config) : Prop := IsMultiReduction c r ∧ IsHeadForm r.1

end Lot
