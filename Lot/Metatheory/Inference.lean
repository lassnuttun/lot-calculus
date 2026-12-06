module

public import Lot.Typing.Rules
public import Lot.Inference.Infer

@[expose] public section

namespace Lot

-- infer e = τ  ⟹  ·, · ⊢ e : τ ⊣ none
def InferenceSoundness : Prop :=
  ∀ {e : Expr} {τ : Ty}, infer e = some τ → Expr.HasType [] [] e τ none

-- ·, · ⊢ e : τ' ⊣ none  ⟹  infer e = τ for some τ of which τ' is an instance
def InferenceCompleteness : Prop :=
  ∀ {e : Expr} {τ' : Ty}, Expr.HasType [] [] e τ' none →
    ∃ τ, infer e = some τ ∧ τ'.IsInstance τ

end Lot
