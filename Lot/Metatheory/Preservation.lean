module

public import Lot.Typing.Rules

@[expose] public section

namespace Lot

def Preservation : Prop :=
  ∀ {Γ : TyCtx} {S : StoreTy} {e e' : Expr} {τ : Ty} {σ σ' : Store},
    Config.HasType Γ S (e, σ) τ → IsReduction (e, σ) (e', σ') →
      ∃ S', S <+: S' ∧ Config.HasType Γ S' (e', σ') τ

end Lot
