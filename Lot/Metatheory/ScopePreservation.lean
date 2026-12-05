module

public import Lot.Metatheory.DeBruijn

@[expose] public section

namespace Lot

def Config.IsClosed (c : Config) : Prop :=
  c.1.IsClosed ∧ c.2.IsClosed

theorem Store.isClosed_iff {σ : Store} : σ.IsClosed ↔ ∀ v ∈ σ, v.IsWellScoped 0 := by
  induction σ with
  | nil => simp [Store.IsClosed]
  | cons v σ ih => simp [Store.IsClosed, ih]

theorem Store.IsClosed.append {σ : Store} {v : Value} (hσ : σ.IsClosed)
    (hv : v.IsWellScoped 0) : Store.IsClosed (σ ++ [v]) := by
  rw [Store.isClosed_iff] at hσ ⊢
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact hσ w hw
  · rw [List.mem_singleton.mp hw]
    exact hv

theorem Store.IsClosed.get {σ : Store} {ℓ : Nat} {v : Value} (hσ : σ.IsClosed)
    (h : σ[ℓ]? = some v) : v.IsWellScoped 0 :=
  Store.isClosed_iff.mp hσ v (List.mem_of_getElem? h)

theorem Store.IsClosed.set {σ : Store} {ℓ : Nat} {v : Value} (hσ : σ.IsClosed)
    (hv : v.IsWellScoped 0) : Store.IsClosed (σ.set ℓ v) := by
  rw [Store.isClosed_iff] at hσ ⊢
  intro w hw
  rcases List.mem_or_eq_of_mem_set hw with hw | rfl
  · exact hσ w hw
  · exact hv

theorem IntOp.eval_isWellScoped (op : IntOp) (a b : Int) (depth : Nat) :
    (op.eval a b).IsWellScoped depth := by
  cases op <;> simp [IntOp.eval, apply_ite, Expr.IsWellScoped, Value.IsWellScoped]

theorem Tuple.get_isWellScoped {t : Tuple} {depth : Nat} (n : Int) (h : t.IsWellScoped depth) :
    (t.get n).IsWellScoped depth := by
  match t with
  | .nil => trivial
  | .cons v t =>
    simp only [Tuple.get]
    split
    · exact h.1
    · exact Tuple.get_isWellScoped (n - 1) h.2

theorem OrdinaryCtx.isWellScoped_of_plug {e : Expr} {depth : Nat} (O : OrdinaryCtx)
    (h : (O.plug e).IsWellScoped depth) : e.IsWellScoped depth := by
  induction O with
  | hole => exact h
  | _ => simp_all [OrdinaryCtx.plug, Expr.IsWellScoped]

theorem OrdinaryCtx.isWellScoped_plug {e e' : Expr} {depth : Nat} (O : OrdinaryCtx)
    (h : (O.plug e).IsWellScoped depth) (h' : e'.IsWellScoped depth) :
    (O.plug e').IsWellScoped depth := by
  induction O with
  | hole => exact h'
  | _ => simp_all [OrdinaryCtx.plug, Expr.IsWellScoped]

mutual
  theorem IsLocalReduction.preservesClosed {c c' : Config} :
      IsLocalReduction c c' → c.IsClosed → c'.IsClosed
    | .beta _ _, hc => ⟨hc.1.1.betaReduce_preservesScope hc.1.2, hc.2⟩
    | .fixUnfold _, hc => ⟨hc.1.betaReduce_preservesScope hc.1, hc.2⟩
    | .intOpEval op a b, hc => ⟨op.eval_isWellScoped a b 0, hc.2⟩
    | .indexEval _ n, hc => ⟨Tuple.get_isWellScoped n hc.1.1, hc.2⟩
    | .consTuple _ _, hc => hc
    | .alloc _, hc => ⟨trivial, hc.2.append hc.1⟩
    | .deref _ _ h, hc => ⟨hc.2.get h, hc.2⟩
    | .assign _ _ _, hc => ⟨trivial, hc.2.set hc.1.2⟩
    | .splitFail _ _, hc => ⟨⟨hc.1.2.1, trivial⟩, hc.2⟩
    | .splitValue _ _ _, hc =>
        ⟨⟨⟨hc.1.2.2, hc.1.1⟩, Expr.IsWellScoped.delay_preservesScope trivial⟩, hc.2⟩
    | .splitChoice _ _ _ _, hc =>
        ⟨⟨⟨hc.1.2.2, hc.1.1.1⟩, Expr.IsWellScoped.delay_preservesScope hc.1.1.2⟩, hc.2⟩
    | .enterSplit _ _ h, hc =>
        have hc' := h.preservesClosed ⟨hc.1.1, hc.2⟩
        ⟨⟨hc.2, hc'.1, hc.1.2⟩, hc'.2⟩
    | .insideSplit _ _ _ h, hc =>
        have hc' := h.preservesClosed ⟨hc.1.2.1, hc.2⟩
        ⟨⟨hc.1.1, hc'.1, hc.1.2.2⟩, hc'.2⟩
    | .splitCommitValue _ _ _ _, hc => ⟨hc.1.2, hc.2⟩
    | .splitCommitChoice _ _ _ _ _, hc => ⟨hc.1.2, hc.2⟩
    | .splitRollback _ _ _, hc => ⟨hc.1.2, hc.1.1⟩
    | .insideChoice _ _ h, hc =>
        have hc' := h.preservesClosed ⟨hc.1.2.1, hc.2⟩
        ⟨⟨hc.1.1, hc'.1, hc.1.2.2⟩, hc'.2⟩
    | .choiceCommitValue _ _ _, hc => ⟨hc.1.2, hc.2⟩
    | .choiceCommitChoice _ _ _ _, hc => ⟨hc.1.2, hc.2⟩
    | .choiceRollback _ _, hc => ⟨hc.1.2, hc.1.1⟩

  theorem IsReduction.preservesClosed {c c' : Config} :
      IsReduction c c' → c.IsClosed → c'.IsClosed
    | .ordinary O h, hc =>
        have hc' := h.preservesClosed ⟨O.isWellScoped_of_plug hc.1, hc.2⟩
        ⟨O.isWellScoped_plug hc.1 hc'.1, hc'.2⟩
    | .ordinaryFail _ _, hc => ⟨trivial, hc.2⟩
    | .ordinaryChoice O _ _ _, hc =>
        have h := O.isWellScoped_of_plug hc.1
        ⟨⟨O.isWellScoped_plug hc.1 h.1, O.isWellScoped_plug hc.1 h.2⟩, hc.2⟩
    | .choiceFail _, hc => ⟨hc.1.2, hc.2⟩
    | .choiceExpose _ _ _, hc => ⟨⟨hc.1.1.1, hc.1.1.2, hc.1.2⟩, hc.2⟩
    | .enterChoice _ h, hc =>
        have hc' := h.preservesClosed ⟨hc.1.1, hc.2⟩
        ⟨⟨hc.2, hc'.1, hc.1.2⟩, hc'.2⟩
end

theorem IsMultiReduction.preservesClosed {c c' : Config}
    (h : IsMultiReduction c c') (hc : c.IsClosed) : c'.IsClosed := by
  induction h with
  | refl => exact hc
  | tail _ h ih => exact h.preservesClosed ih

end Lot
