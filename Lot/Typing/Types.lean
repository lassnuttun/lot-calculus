module

public import Mathlib.Data.Finset.Basic

@[expose] public section

namespace Lot

inductive Ty where
  | int                  -- int
  | unit                 -- unit
  | arrow (τ₁ τ₂ : Ty)   -- τ₁ → τ₂
  | list (τ : Ty)        -- [τ]
  | ref (τ : Ty)         -- τ ref
  | tvar (α : Nat)       -- α
  deriving DecidableEq

abbrev TyCtx := List Ty

abbrev StoreTy := List Ty

def Ty.vars : Ty → Finset Nat
  | .int | .unit => ∅
  | .arrow τ₁ τ₂ => τ₁.vars ∪ τ₂.vars
  | .list τ | .ref τ => τ.vars
  | .tvar α => {α}

abbrev TySubst := Nat → Ty

def Ty.subst (s : TySubst) : Ty → Ty
  | .int => .int
  | .unit => .unit
  | .arrow τ₁ τ₂ => .arrow (τ₁.subst s) (τ₂.subst s)
  | .list τ => .list (τ.subst s)
  | .ref τ => .ref (τ.subst s)
  | .tvar α => s α

def TySubst.empty : TySubst := fun α => .tvar α

def TySubst.single (α : Nat) (τ : Ty) : TySubst := fun β => if β = α then τ else .tvar β

def TySubst.andThen (s₁ s₂ : TySubst) : TySubst := fun α => (s₁ α).subst s₂

def Ty.IsInstance (τ' τ : Ty) : Prop := ∃ s, τ' = τ.subst s

end Lot
