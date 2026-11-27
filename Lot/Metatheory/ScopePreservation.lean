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

theorem IntOp.eval_isWellScoped (op : IntOp) (a b : Int) (depth : Nat) :
    (op.eval a b).IsWellScoped depth := by
  cases op <;> simp only [IntOp.eval] <;> (try split) <;> trivial

theorem EvalCtx.isWellScoped_of_plug {e : Expr} {depth : Nat} (E : EvalCtx)
    (h : (E.plug e).IsWellScoped depth) : e.IsWellScoped depth := by
  induction E with
  | hole => exact h
  | ordinary O E ih => cases O <;> simp_all [EvalCtx.plug, OrdinaryCtx.plug, Expr.IsWellScoped]
  | _ => simp_all [EvalCtx.plug, Expr.IsWellScoped]

theorem EvalCtx.isWellScoped_plug {e e' : Expr} {depth : Nat} (E : EvalCtx)
    (h : (E.plug e).IsWellScoped depth) (h' : e'.IsWellScoped depth) :
    (E.plug e').IsWellScoped depth := by
  induction E with
  | hole => exact h'
  | ordinary O E ih => cases O <;> simp_all [EvalCtx.plug, OrdinaryCtx.plug, Expr.IsWellScoped]
  | _ => simp_all [EvalCtx.plug, Expr.IsWellScoped]

theorem IsReduction.preservesClosed {c c' : Config} (h : IsReduction c c') (hc : c.IsClosed) :
    c'.IsClosed := by
  induction h with
  | ordinaryFail O => cases O <;> simp_all [Config.IsClosed, Expr.IsWellScoped]
  | ordinaryChoice O => cases O <;> simp_all [Config.IsClosed, OrdinaryCtx.plug, Expr.IsWellScoped]
  | context E _ ih =>
    obtain ⟨he, hσ⟩ := hc
    obtain ⟨he', hσ'⟩ := ih ⟨E.isWellScoped_of_plug he, hσ⟩
    exact ⟨E.isWellScoped_plug he he', hσ'⟩
  | enterChoice b _ ih | enterSplit f g _ ih =>
    obtain ⟨he, hσ⟩ := hc
    simp only [Config.IsClosed, Expr.IsWellScoped] at he ih ⊢
    have := ih ⟨he.1, hσ⟩
    simp_all
  | alloc v =>
    simp only [Config.IsClosed, Expr.IsWellScoped, Store.isClosed_iff] at hc ⊢
    refine ⟨trivial, fun w hw => ?_⟩
    rcases List.mem_append.mp hw with hw | hw
    · exact hc.2 w hw
    · rw [List.mem_singleton.mp hw]
      exact hc.1
  | deref ℓ v h =>
    simp only [Config.IsClosed, Expr.IsWellScoped, Store.isClosed_iff] at hc ⊢
    exact ⟨hc.2 v (List.mem_of_getElem? h), hc.2⟩
  | assign ℓ v h =>
    simp only [Config.IsClosed, Expr.IsWellScoped, Store.isClosed_iff] at hc ⊢
    refine ⟨trivial, fun w hw => ?_⟩
    rcases List.mem_or_eq_of_mem_set hw with hw | rfl
    · exact hc.2 w hw
    · exact hc.1.2
  | choiceRollback | splitRollback =>
    simp_all [Config.IsClosed, Expr.IsWellScoped]
  | _ =>
    simp_all [Config.IsClosed, Expr.IsWellScoped, Value.IsWellScoped, Tuple.IsWellScoped,
      Expr.force]
    all_goals first
      | exact Expr.IsWellScoped.betaReduce_preservesScope hc.1.1 hc.1.2
      | exact Expr.IsWellScoped.betaReduce_preservesScope hc.1 hc.1
      | exact IntOp.eval_isWellScoped _ _ _ _
      | exact Expr.IsWellScoped.delay_preservesScope (by first | trivial | simp_all)

theorem IsMultiReduction.preservesClosed {c c' : Config}
    (h : IsMultiReduction c c') (hc : c.IsClosed) : c'.IsClosed := by
  induction h with
  | refl => exact hc
  | tail _ h ih => exact h.preservesClosed ih

end Lot
