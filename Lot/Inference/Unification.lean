module

public import Lot.Inference.Constraints

@[expose] public section

namespace Lot

def Ty.size : Ty → Nat
  | .int | .unit | .tvar _ => 1
  | .arrow τ₁ τ₂ => τ₁.size + τ₂.size + 1
  | .list τ | .ref τ => τ.size + 1

def Constraints.size : Constraints → Nat
  | [] => 0
  | (τ₁, τ₂) :: (C : Constraints) => τ₁.size + τ₂.size + C.size

def Ty.occurs (α : Nat) : Ty → Bool
  | .int | .unit => false
  | .tvar β => α == β
  | .arrow τ₁ τ₂ => τ₁.occurs α || τ₂.occurs α
  | .list τ | .ref τ => τ.occurs α

def unifyStep (elim : Constraints → Option TySubst) : Nat → Constraints → Option TySubst
  | _, [] => some .empty
  | 0, _ :: _ => none
  | m + 1, (τ₁, τ₂) :: (C : Constraints) =>
      if τ₁ = τ₂ then unifyStep elim m C
      else match τ₁, τ₂ with
        | .tvar α, τ | τ, .tvar α =>
            if τ.occurs α then none
            else do
              let s ← elim (C.subst (.single α τ))
              return (TySubst.single α τ).andThen s
        | .arrow τ₁ τ₂, .arrow τ₁' τ₂' => unifyStep elim m ((τ₁, τ₁') :: (τ₂, τ₂') :: C)
        | .list τ, .list τ' | .ref τ, .ref τ' => unifyStep elim m ((τ, τ') :: C)
        | _, _ => none

def unifyVars : Nat → Constraints → Option TySubst
  | 0, C => unifyStep (fun _ => none) C.size C
  | n + 1, C => unifyStep (unifyVars n) C.size C

def unify (C : Constraints) : Option TySubst := unifyVars C.size C

end Lot
