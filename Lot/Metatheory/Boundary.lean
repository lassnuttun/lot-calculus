module

public import Lot.Core.Reduction

@[expose] public section

namespace Lot

open Relation

/-! ## `split` -/

theorem IsMultiReduction.insideSplit {c c' : Config} (O : OrdinaryCtx) (σ₀ : Store) (f g : Expr)
    (h : IsMultiReduction c c') :
    IsMultiReduction (O.plug (.splitSaved σ₀ c.1 f g), c.2)
      (O.plug (.splitSaved σ₀ c'.1 f g), c'.2) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h ih => exact ih.tail (.ordinary O (.insideSplit σ₀ f g h))

-- ⟨e, σ⟩ →* ⟨e', σ'⟩  ⟹  e = e' and σ = σ', or ⟨O[split e f g], σ⟩ →* ⟨O[split_σ e' f g], σ'⟩
theorem IsMultiReduction.enterSplit {e e' : Expr} {σ σ' : Store} (O : OrdinaryCtx) (f g : Expr)
    (h : IsMultiReduction (e, σ) (e', σ')) :
    (e = e' ∧ σ = σ') ∨
      IsMultiReduction (O.plug (.split e f g), σ) (O.plug (.splitSaved σ e' f g), σ') := by
  rcases h.cases_head with h | ⟨⟨e₁, σ₁⟩, h₁, h⟩
  · exact .inl (Prod.mk.inj h)
  · exact .inr (ReflTransGen.head (.ordinary O (.enterSplit f g h₁))
      (IsMultiReduction.insideSplit O σ f g h))

-- ⟨e, σ⟩ →* ⟨fail, σ₁⟩  ⟹  ⟨O[split e f g], σ⟩ →* ⟨O[f ()], σ⟩
theorem IsMultiReduction.split_rollback {e : Expr} {σ σ₁ : Store} (O : OrdinaryCtx) (f g : Expr)
    (h : IsMultiReduction (e, σ) (.fail, σ₁)) :
    IsMultiReduction (O.plug (.split e f g), σ) (O.plug f.force, σ) := by
  rcases h.enterSplit O f g with ⟨rfl, rfl⟩ | h
  · exact ReflTransGen.single (.ordinary O (.splitFail f g))
  · exact (h.tail (.ordinary O (.splitRollback σ f g))).tail (.ordinary O (.splitFail f g))

-- ⟨e, σ⟩ →* ⟨v, σ₁⟩  ⟹  ⟨O[split e f g], σ⟩ →* ⟨O[g v (λ_. fail)], σ₁⟩
theorem IsMultiReduction.split_commitValue {e : Expr} {v : Value} {σ σ₁ : Store} (O : OrdinaryCtx)
    (f g : Expr) (h : IsMultiReduction (e, σ) (.val v, σ₁)) :
    IsMultiReduction (O.plug (.split e f g), σ)
      (O.plug (.app (.app g (.val v)) Expr.fail.delay), σ₁) := by
  rcases h.enterSplit O f g with ⟨rfl, rfl⟩ | h
  · exact ReflTransGen.single (.ordinary O (.splitValue v f g))
  · exact (h.tail (.ordinary O (.splitCommitValue σ v f g))).tail (.ordinary O (.splitValue v f g))

-- ⟨e, σ⟩ →* ⟨v | e', σ₁⟩  ⟹  ⟨O[split e f g], σ⟩ →* ⟨O[g v (λ_. e')], σ₁⟩
theorem IsMultiReduction.split_commitChoice {e e' : Expr} {v : Value} {σ σ₁ : Store}
    (O : OrdinaryCtx) (f g : Expr) (h : IsMultiReduction (e, σ) (.choice (.val v) e', σ₁)) :
    IsMultiReduction (O.plug (.split e f g), σ) (O.plug (.app (.app g (.val v)) e'.delay), σ₁) := by
  rcases h.enterSplit O f g with ⟨rfl, rfl⟩ | h
  · exact ReflTransGen.single (.ordinary O (.splitChoice v e' f g))
  · exact (h.tail (.ordinary O (.splitCommitChoice σ v e' f g))).tail
      (.ordinary O (.splitChoice v e' f g))

/-! ## `|` -/

theorem IsMultiReduction.insideChoice {c c' : Config} (σ₀ : Store) (e₂ : Expr)
    (h : IsMultiReduction c c') :
    IsMultiReduction (.choiceSaved σ₀ c.1 e₂, c.2) (.choiceSaved σ₀ c'.1 e₂, c'.2) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h ih => exact ih.tail (.ordinary .hole (.insideChoice σ₀ e₂ h))

-- ⟨e₁, σ⟩ →* ⟨e₁', σ'⟩  ⟹  e₁ = e₁' and σ = σ', or ⟨e₁ | e₂, σ⟩ →* ⟨e₁' |_σ e₂, σ'⟩
theorem IsMultiReduction.enterChoice {e₁ e₁' : Expr} {σ σ' : Store} (e₂ : Expr)
    (h : IsMultiReduction (e₁, σ) (e₁', σ')) :
    (e₁ = e₁' ∧ σ = σ') ∨ IsMultiReduction (.choice e₁ e₂, σ) (.choiceSaved σ e₁' e₂, σ') := by
  rcases h.cases_head with h | ⟨⟨e, σ₁⟩, h₁, h⟩
  · exact .inl (Prod.mk.inj h)
  · exact .inr (ReflTransGen.head (.enterChoice e₂ h₁) (IsMultiReduction.insideChoice σ e₂ h))

-- ⟨e₁, σ⟩ →* ⟨fail, σ₁⟩  ⟹  ⟨e₁ | e₂, σ⟩ →* ⟨e₂, σ⟩
theorem IsMultiReduction.choice_rollback {e₁ : Expr} {σ σ₁ : Store} (e₂ : Expr)
    (h : IsMultiReduction (e₁, σ) (.fail, σ₁)) : IsMultiReduction (.choice e₁ e₂, σ) (e₂, σ) := by
  rcases h.enterChoice e₂ with ⟨rfl, rfl⟩ | h
  · exact ReflTransGen.single (.choiceFail e₂)
  · exact (h.tail (.ordinary .hole (.choiceRollback σ e₂))).tail (.choiceFail e₂)

-- ⟨e₁, σ⟩ →* ⟨v, σ₁⟩  ⟹  ⟨e₁ | e₂, σ⟩ →* ⟨v | e₂, σ₁⟩
theorem IsMultiReduction.choice_commitValue {e₁ : Expr} {v : Value} {σ σ₁ : Store} (e₂ : Expr)
    (h : IsMultiReduction (e₁, σ) (.val v, σ₁)) :
    IsMultiReduction (.choice e₁ e₂, σ) (.choice (.val v) e₂, σ₁) := by
  rcases h.enterChoice e₂ with ⟨rfl, rfl⟩ | h
  · exact ReflTransGen.refl
  · exact h.tail (.ordinary .hole (.choiceCommitValue σ v e₂))

-- ⟨e₁, σ⟩ →* ⟨v | e', σ₁⟩  ⟹  ⟨e₁ | e₂, σ⟩ →* ⟨v | (e' | e₂), σ₁⟩
theorem IsMultiReduction.choice_commitChoice {e₁ e' : Expr} {v : Value} {σ σ₁ : Store}
    (e₂ : Expr) (h : IsMultiReduction (e₁, σ) (.choice (.val v) e', σ₁)) :
    IsMultiReduction (.choice e₁ e₂, σ) (.choice (.val v) (.choice e' e₂), σ₁) := by
  rcases h.enterChoice e₂ with ⟨rfl, rfl⟩ | h
  · exact ReflTransGen.single (.choiceExpose v e' e₂)
  · exact (h.tail (.ordinary .hole (.choiceCommitChoice σ v e' e₂))).tail (.choiceExpose v e' e₂)

end Lot
