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

abbrev Store := List Value

abbrev Config := Expr × Store

inductive IsReduction : Config → Config → Prop where
  -- ## Failure and choice pass through an ordinary operation
  -- ⟨O[fail], σ⟩ → ⟨fail, σ⟩
  | ordinaryFail (O : OrdinaryCtx) {σ : Store} : IsReduction (O.plug .fail, σ) (.fail, σ)
  -- ⟨O[v | e], σ⟩ → ⟨O[v] | O[e], σ⟩
  | ordinaryChoice (O : OrdinaryCtx) (v : Value) (e : Expr) {σ : Store} :
      IsReduction (O.plug (.choice (.val v) e), σ)
        (.choice (O.plug (.val v)) (O.plug e), σ)

  -- ## Choice
  -- ⟨fail | e, σ⟩ → ⟨e, σ⟩
  | choiceFail (e : Expr) {σ : Store} : IsReduction (.choice .fail e, σ) (e, σ)
  -- ⟨(v | a) | b, σ⟩ → ⟨v | (a | b), σ⟩
  | choiceExpose (v : Value) (a b : Expr) {σ : Store} :
      IsReduction (.choice (.choice (.val v) a) b, σ) (.choice (.val v) (.choice a b), σ)

  -- ## Computation
  -- ⟨(λx. e) v, σ⟩ → ⟨e{v/x}, σ⟩
  | beta (e : Expr) (v : Value) {σ : Store} :
      IsReduction (.app (.lam e) (.val v), σ) (e.betaReduce (.val v), σ)
  -- ⟨fix (λx. e), σ⟩ → ⟨e{fix (λx. e)/x}, σ⟩
  | fixUnfold (e : Expr) {σ : Store} :
      IsReduction (.fix (.lam e), σ) (e.betaReduce (.fix (.lam e)), σ)
  -- ⟨n₁ ⊕ n₂, σ⟩ → ⟨n, σ⟩   (n = n₁ ⊕ n₂; a failed comparison gives fail)
  | intOpEval (op : IntOp) (n₁ n₂ : Int) {σ : Store} :
      IsReduction (.intOp op (.int n₁) (.int n₂), σ) (op.eval n₁ n₂, σ)
  -- ⟨⟨t⟩[−(n+1)], σ⟩ → ⟨fail, σ⟩
  | indexNegative (t : Tuple) (n : Nat) {σ : Store} :
      IsReduction (.index (.tuple t) (.int (Int.negSucc n)), σ) (.fail, σ)
  -- ⟨⟨[]⟩[n], σ⟩ → ⟨fail, σ⟩
  | indexEmpty (n : Nat) {σ : Store} :
      IsReduction (.index .nil (.int (Int.ofNat n)), σ) (.fail, σ)
  -- ⟨⟨v :: t⟩[0], σ⟩ → ⟨v, σ⟩
  | indexZero (v : Value) (t : Tuple) {σ : Store} :
      IsReduction (.index (.tuple (.cons v t)) (.int 0), σ) (.val v, σ)
  -- ⟨⟨v :: t⟩[n+1], σ⟩ → ⟨⟨t⟩[n], σ⟩
  | indexSucc (v : Value) (t : Tuple) (n : Nat) {σ : Store} :
      IsReduction (.index (.tuple (.cons v t)) (.int (Int.ofNat (n + 1))), σ)
        (.index (.tuple t) (.int (Int.ofNat n)), σ)
  -- ⟨v :: ⟨t⟩, σ⟩ → ⟨⟨v :: t⟩, σ⟩
  | consTuple (v : Value) (t : Tuple) {σ : Store} :
      IsReduction (.cons (.val v) (.tuple t), σ) (.tuple (.cons v t), σ)
  -- ⟨case ⟨[]⟩ of f g, σ⟩ → ⟨f (), σ⟩
  | tupleCaseEmpty (f g : Expr) {σ : Store} :
      IsReduction (.tupleCase .nil f g, σ) (f.force, σ)
  -- ⟨case ⟨v :: t⟩ of f g, σ⟩ → ⟨g v ⟨t⟩, σ⟩
  | tupleCaseCons (v : Value) (t : Tuple) (f g : Expr) {σ : Store} :
      IsReduction (.tupleCase (.tuple (.cons v t)) f g, σ)
        (.app (.app g (.val v)) (.tuple t), σ)
  -- ⟨split fail f g, σ⟩ → ⟨f (), σ⟩
  | splitFail (f g : Expr) {σ : Store} : IsReduction (.split .fail f g, σ) (f.force, σ)
  -- ⟨split v f g, σ⟩ → ⟨g v (λ_. fail), σ⟩
  | splitValue (v : Value) (f g : Expr) {σ : Store} :
      IsReduction (.split (.val v) f g, σ) (.app (.app g (.val v)) Expr.fail.delay, σ)
  -- ⟨split (v | e) f g, σ⟩ → ⟨g v (λ_. e), σ⟩
  | splitChoice (v : Value) (e f g : Expr) {σ : Store} :
      IsReduction (.split (.choice (.val v) e) f g, σ) (.app (.app g (.val v)) e.delay, σ)

  -- ## Store
  -- ⟨ref v, σ⟩ → ⟨ℓ, σ ++ [v]⟩   (ℓ = |σ|)
  --
  -- The new location is always `|σ|`. This fixes the allocator, which is harmless as long as no
  -- theorem runs a program in a larger store (as the frame rule of separation logic would).
  | alloc (v : Value) {σ : Store} :
      IsReduction (.ref (.val v), σ) (.loc σ.length, σ ++ [v])
  -- ⟨!ℓ, σ⟩ → ⟨v, σ⟩   (σ(ℓ) = v)
  | deref (ℓ : Nat) (v : Value) {σ : Store} (h : σ[ℓ]? = some v) :
      IsReduction (.deref (.loc ℓ), σ) (.val v, σ)
  -- ⟨ℓ := v, σ⟩ → ⟨(), σ[ℓ ↦ v]⟩   (ℓ < |σ|)
  | assign (ℓ : Nat) (v : Value) {σ : Store} (h : ℓ < σ.length) :
      IsReduction (.assign (.loc ℓ) (.val v), σ) (.unit, σ.set ℓ v)

  -- ## Failure boundaries: commit and rollback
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
  -- ⟨split⟨σ₀⟩ v f g, σ⟩ → ⟨split v f g, σ⟩
  | splitCommitValue (σ₀ : Store) (v : Value) (f g : Expr) {σ : Store} :
      IsReduction (.splitSaved σ₀ (.val v) f g, σ) (.split (.val v) f g, σ)
  -- ⟨split⟨σ₀⟩ (v | e) f g, σ⟩ → ⟨split (v | e) f g, σ⟩
  | splitCommitChoice (σ₀ : Store) (v : Value) (e f g : Expr) {σ : Store} :
      IsReduction (.splitSaved σ₀ (.choice (.val v) e) f g, σ)
        (.split (.choice (.val v) e) f g, σ)
  -- ⟨split⟨σ₀⟩ fail f g, σ⟩ → ⟨split fail f g, σ₀⟩
  | splitRollback (σ₀ : Store) (f g : Expr) {σ : Store} :
      IsReduction (.splitSaved σ₀ .fail f g, σ) (.split .fail f g, σ₀)

  -- ## Evaluation contexts and failure boundaries
  -- `split [·] f g` and `[·] | b` are not in `EvalCtx`:
  -- they are entered only by the last two rules.
  --    ⟨e, σ⟩ → ⟨e', σ'⟩
  -- ───────────────────────
  -- ⟨E[e], σ⟩ → ⟨E[e'], σ'⟩
  | context (E : EvalCtx) {e e' : Expr} {σ σ' : Store} :
      IsReduction (e, σ) (e', σ') → IsReduction (E.plug e, σ) (E.plug e', σ')
  --      ⟨e, σ⟩ → ⟨e', σ'⟩
  -- ────────────────────────────
  -- ⟨e | b, σ⟩ → ⟨e' |⟨σ⟩ b, σ'⟩
  | enterChoice (b : Expr) {e e' : Expr} {σ σ' : Store} :
      IsReduction (e, σ) (e', σ') →
        IsReduction (.choice e b, σ) (.choiceSaved σ e' b, σ')
  --            ⟨e, σ⟩ → ⟨e', σ'⟩
  -- ────────────────────────────────────────
  -- ⟨split e f g, σ⟩ → ⟨split⟨σ⟩ e' f g, σ'⟩
  | enterSplit (f g : Expr) {e e' : Expr} {σ σ' : Store} :
      IsReduction (e, σ) (e', σ') →
        IsReduction (.split e f g, σ) (.splitSaved σ e' f g, σ')

abbrev IsMultiReduction := Relation.ReflTransGen IsReduction

def Evaluates (c r : Config) : Prop := IsMultiReduction c r ∧ IsHeadForm r.1

end Lot
