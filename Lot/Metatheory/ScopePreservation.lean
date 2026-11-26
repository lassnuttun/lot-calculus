module

public import Lot.Metatheory.DeBruijn

@[expose] public section

namespace Lot

theorem IntOp.eval_isWellScoped (op : IntOp) (a b : Int) (depth : Nat) :
    (op.eval a b).IsWellScoped depth := by
  cases op <;> simp only [IntOp.eval] <;> (try split) <;> trivial

theorem IsLocalReduction.preservesWellScoped {e e' : Expr} {depth : Nat}
    (h : IsLocalReduction e e') (he : e.IsWellScoped depth) :
    e'.IsWellScoped depth := by
  cases h <;> simp_all [Expr.IsWellScoped, Value.IsWellScoped, Tuple.IsWellScoped, Expr.force]
  all_goals first
    | exact Expr.IsWellScoped.betaReduce_preservesScope he.1 he.2
    | exact Expr.IsWellScoped.betaReduce_preservesScope he he
    | exact IntOp.eval_isWellScoped _ _ _ _
    | exact Expr.IsWellScoped.delay_preservesScope (by trivial)
    | exact Expr.IsWellScoped.delay_preservesScope he.1.2

theorem HeadCtx.preservesWellScoped {e e' : Expr} {depth : Nat} (H : HeadCtx)
    (h : e.IsWellScoped depth → e'.IsWellScoped depth)
    (he : (H.plug e).IsWellScoped depth) : (H.plug e').IsWellScoped depth := by
  induction H <;> simp_all [HeadCtx.plug, Expr.IsWellScoped]

theorem ValueCtx.preservesWellScoped {e e' : Expr} {depth : Nat} (R : ValueCtx)
    (h : e.IsWellScoped depth → e'.IsWellScoped depth)
    (he : (R.plug e).IsWellScoped depth) : (R.plug e').IsWellScoped depth := by
  induction R <;> simp_all [ValueCtx.plug, Expr.IsWellScoped]

theorem IsHeadReduction.preservesWellScoped {e e' : Expr} {depth : Nat}
    (h : IsHeadReduction e e') (he : e.IsWellScoped depth) :
    e'.IsWellScoped depth := by
  cases h with
  | context H h => exact H.preservesWellScoped h.preservesWellScoped he

theorem IsReduction.preservesWellScoped {e e' : Expr} {depth : Nat}
    (h : IsReduction e e') (he : e.IsWellScoped depth) :
    e'.IsWellScoped depth := by
  cases h with
  | context R h => exact R.preservesWellScoped h.preservesWellScoped he
  | choiceFail R v => exact R.preservesWellScoped And.left he

theorem IsMultiReduction.preservesWellScoped {e e' : Expr} {depth : Nat}
    (h : IsMultiReduction e e') (he : e.IsWellScoped depth) :
    e'.IsWellScoped depth := by
  induction h with
  | refl => exact he
  | tail _ h ih => exact h.preservesWellScoped ih

theorem IsMultiReduction.preservesClosed {e e' : Expr}
    (h : IsMultiReduction e e') (he : e.IsClosed) : e'.IsClosed := by
  exact h.preservesWellScoped he

end Lot
