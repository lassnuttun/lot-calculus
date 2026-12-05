module

public import Lot.Typing.Rules
public import Lot.Metatheory.NormalForms

@[expose] public section

namespace Lot

def Preservation : Prop :=
  ∀ {Γ : TyCtx} {S : StoreTy} {e e' : Expr} {τ : Ty} {σ σ' : Store},
    Config.HasType Γ S (e, σ) τ → IsReduction (e, σ) (e', σ') →
      ∃ S', S <+: S' ∧ Config.HasType Γ S' (e', σ') τ

def Progress : Prop :=
  ∀ {S : StoreTy} {e : Expr} {τ : Ty} {σ : Store},
    Config.HasType [] S (e, σ) τ → IsHeadForm e ∨ ∃ c', IsReduction (e, σ) c'

def TypeSoundness : Prop :=
  ∀ {S : StoreTy} {e e' : Expr} {τ : Ty} {σ σ' : Store},
    Config.HasType [] S (e, σ) τ →
      IsMultiReduction (e, σ) (e', σ') → Config.IsNormalForm (e', σ') →
        IsHeadForm e' ∧ ∃ S', Config.HasType [] S' (e', σ') τ

end Lot
