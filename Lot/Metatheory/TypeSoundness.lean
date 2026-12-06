module

public import Lot.Metatheory.NormalForms
public import Lot.Metatheory.Progress
public import Lot.Metatheory.Preservation

@[expose] public section

namespace Lot

theorem IsMultiReduction.preserves {Γ : TyCtx} {S : StoreTy} {τ : Ty} {c c' : Config}
    (h : IsMultiReduction c c') (hc : Config.HasType Γ S c τ) :
    ∃ S', Config.HasType Γ S' c' τ := by
  induction h with
  | refl => exact ⟨S, hc⟩
  | tail _ h ih =>
    obtain ⟨S', hc'⟩ := ih
    obtain ⟨S'', _, hc''⟩ := h.preserves Γ S' τ hc'
    exact ⟨S'', hc''⟩

theorem Config.HasType.typeSoundness {S : StoreTy} {e e' : Expr} {τ : Ty} {σ σ' : Store}
    (hc : Config.HasType [] S (e, σ) τ) (h : IsMultiReduction (e, σ) (e', σ'))
    (hn : Config.IsNormalForm (e', σ')) :
    IsHeadForm e' ∧ ∃ S', Config.HasType [] S' (e', σ') τ := by
  obtain ⟨S', hc'⟩ := h.preserves hc
  rcases hc'.progress with hf | ⟨c, hr⟩
  · exact ⟨hf, S', hc'⟩
  · exact absurd hr (hn c)

end Lot
