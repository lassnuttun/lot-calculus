module

public import Lot.Metatheory.Inference.Unification

@[expose] public section

namespace Lot

/-- Every type variable of τ is below n. -/
def Ty.Below (n : Nat) (τ : Ty) : Prop := ∀ α ∈ τ.vars, α < n

/-- Every type variable of C is below n. -/
def Constraints.Below (n : Nat) (C : Constraints) : Prop := ∀ α ∈ C.vars, α < n

/-- s₁ and s₂ agree on every type variable below n. -/
def TySubst.AgreeBelow (n : Nat) (s₁ s₂ : TySubst) : Prop := ∀ α < n, s₁ α = s₂ α

def TySubst.update (s : TySubst) (n : Nat) (τ : Ty) : TySubst :=
  fun β => if β = n then τ else s β

@[simp] theorem Ty.below_int (n : Nat) : Ty.Below n .int := by simp [Ty.Below, Ty.vars]
@[simp] theorem Ty.below_unit (n : Nat) : Ty.Below n .unit := by simp [Ty.Below, Ty.vars]
@[simp] theorem Ty.below_tvar {n α : Nat} : Ty.Below n (.tvar α) ↔ α < n := by
  simp [Ty.Below, Ty.vars]
@[simp] theorem Ty.below_arrow {n : Nat} {τ₁ τ₂ : Ty} :
    Ty.Below n (.arrow τ₁ τ₂) ↔ Ty.Below n τ₁ ∧ Ty.Below n τ₂ := by
  simp only [Ty.Below, Ty.vars, Finset.mem_union]
  grind
@[simp] theorem Ty.below_list {n : Nat} {τ : Ty} : Ty.Below n (.list τ) ↔ Ty.Below n τ := by
  simp [Ty.Below, Ty.vars]
@[simp] theorem Ty.below_ref {n : Nat} {τ : Ty} : Ty.Below n (.ref τ) ↔ Ty.Below n τ := by
  simp [Ty.Below, Ty.vars]

theorem Ty.Below.mono {m n : Nat} {τ : Ty} (h : Ty.Below m τ) (hmn : m ≤ n) : Ty.Below n τ :=
  fun α hα => lt_of_lt_of_le (h α hα) hmn

@[simp] theorem Constraints.below_nil (n : Nat) : Constraints.Below n [] := by
  simp [Constraints.Below, Constraints.vars]
@[simp] theorem Constraints.below_cons {n : Nat} {τ₁ τ₂ : Ty} {C : Constraints} :
    Constraints.Below n ((τ₁, τ₂) :: C) ↔
      Ty.Below n τ₁ ∧ Ty.Below n τ₂ ∧ Constraints.Below n C := by
  simp only [Constraints.Below, Ty.Below, Constraints.vars, Finset.mem_union]
  grind
@[simp] theorem Constraints.below_append {n : Nat} {C₁ C₂ : Constraints} :
    Constraints.Below n (C₁ ++ C₂) ↔ Constraints.Below n C₁ ∧ Constraints.Below n C₂ := by
  induction C₁ with
  | nil => simp
  | cons c C₁ ih =>
    obtain ⟨τ₁, τ₂⟩ := c
    simp [ih, and_assoc]

theorem Constraints.Below.mono {m n : Nat} {C : Constraints} (h : Constraints.Below m C)
    (hmn : m ≤ n) : Constraints.Below n C :=
  fun α hα => lt_of_lt_of_le (h α hα) hmn

theorem TySubst.AgreeBelow.refl (n : Nat) (s : TySubst) : TySubst.AgreeBelow n s s :=
  fun _ _ => rfl

theorem TySubst.AgreeBelow.trans {n : Nat} {s₁ s₂ s₃ : TySubst} (h₁ : TySubst.AgreeBelow n s₁ s₂)
    (h₂ : TySubst.AgreeBelow n s₂ s₃) : TySubst.AgreeBelow n s₁ s₃ :=
  fun α hα => (h₁ α hα).trans (h₂ α hα)

theorem TySubst.AgreeBelow.mono {m n : Nat} {s₁ s₂ : TySubst} (h : TySubst.AgreeBelow n s₁ s₂)
    (hmn : m ≤ n) : TySubst.AgreeBelow m s₁ s₂ :=
  fun α hα => h α (lt_of_lt_of_le hα hmn)

theorem TySubst.agreeBelow_update (s : TySubst) {n m : Nat} (hnm : n ≤ m) (τ : Ty) :
    TySubst.AgreeBelow n s (s.update m τ) := by
  intro α hα
  simp [TySubst.update, show α ≠ m by omega]

theorem Ty.subst_congr {n : Nat} {τ : Ty} {s₁ s₂ : TySubst} (h : TySubst.AgreeBelow n s₁ s₂)
    (hτ : Ty.Below n τ) : τ.subst s₁ = τ.subst s₂ := by
  induction τ with
  | tvar α => exact h α (Ty.below_tvar.mp hτ)
  | int | unit => rfl
  | arrow τ₁ τ₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := Ty.below_arrow.mp hτ
    simp [Ty.subst, ih₁ h₁, ih₂ h₂]
  | list τ ih => simp [Ty.subst, ih (Ty.below_list.mp hτ)]
  | ref τ ih => simp [Ty.subst, ih (Ty.below_ref.mp hτ)]

theorem TySubst.Solves.congr {n : Nat} {C : Constraints} {s₁ s₂ : TySubst}
    (h : TySubst.AgreeBelow n s₁ s₂) (hC : Constraints.Below n C) (hs : s₁.Solves C) :
    s₂.Solves C := by
  induction C with
  | nil => exact fun _ hc => nomatch hc
  | cons c C ih =>
    obtain ⟨τ₁, τ₂⟩ := c
    obtain ⟨hτ₁, hτ₂, hC⟩ := Constraints.below_cons.mp hC
    obtain ⟨hhead, hs⟩ := TySubst.solves_cons.mp hs
    refine TySubst.solves_cons.mpr ⟨?_, ih hC hs⟩
    simpa [Ty.subst_congr h hτ₁, Ty.subst_congr h hτ₂] using hhead

theorem TyCtx.map_congr {n : Nat} {Γ : TyCtx} {s₁ s₂ : TySubst} (h : TySubst.AgreeBelow n s₁ s₂)
    (hΓ : ∀ τ ∈ Γ, Ty.Below n τ) : Γ.map (Ty.subst s₁) = Γ.map (Ty.subst s₂) :=
  List.map_congr_left fun τ hτ => Ty.subst_congr h (hΓ τ hτ)

end Lot
