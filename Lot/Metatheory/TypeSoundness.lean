module

public import Lot.Metatheory.NormalForms
public import Lot.Metatheory.Progress
public import Lot.Metatheory.Preservation

@[expose] public section

namespace Lot

def TypeSoundness : Prop :=
  ∀ {S : StoreTy} {e e' : Expr} {τ : Ty} {σ σ' : Store},
    Config.HasType [] S (e, σ) τ →
      IsMultiReduction (e, σ) (e', σ') → Config.IsNormalForm (e', σ') →
        IsHeadForm e' ∧ ∃ S', Config.HasType [] S' (e', σ') τ

end Lot
