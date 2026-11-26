module

public import Lot.Core.Reduction

@[expose] public section
namespace Lot

def Expr.IsWellScopedAvoiding (depth hole : Nat) : Expr → Prop
  | .var n => n < depth ∧ n ≠ hole
  | .lam b => b.IsWellScopedAvoiding (depth + 1) (hole + 1)
  | .fix a => a.IsWellScopedAvoiding depth hole
  | .app a b | .index a b | .intOp _ a b | .choice a b | .cons a b =>
      a.IsWellScopedAvoiding depth hole ∧ b.IsWellScopedAvoiding depth hole
  | .split a b c | .tupleCase a b c =>
      a.IsWellScopedAvoiding depth hole ∧ b.IsWellScopedAvoiding depth hole ∧
        c.IsWellScopedAvoiding depth hole
  | _ => True

theorem Expr.IsWellScoped.shiftUp_avoidsInsertedBinder {e : Expr} {depth cutoff : Nat}
    (h : e.IsWellScoped depth) (hc : cutoff ≤ depth) :
    (e.shift 1 cutoff).IsWellScopedAvoiding (depth + 1) cutoff := by
  induction e generalizing depth cutoff <;>
    simp_all [Expr.shift, Expr.IsWellScoped, Expr.IsWellScopedAvoiding]
  case var n =>
    simp only [shiftIndex]
    split <;> (try simp_all) <;> omega

theorem Expr.IsWellScopedAvoiding.shiftUp_preservesAvoidance {e : Expr} {depth hole cutoff : Nat}
    (h : e.IsWellScopedAvoiding depth hole) (hc : cutoff ≤ depth) (hh : cutoff ≤ hole) :
    (e.shift 1 cutoff).IsWellScopedAvoiding (depth + 1) (hole + 1) := by
  induction e generalizing depth hole cutoff <;>
    simp_all [Expr.shift, Expr.IsWellScopedAvoiding]
  case var n =>
    simp only [shiftIndex]
    split <;> (try simp_all)
    omega

theorem Expr.IsWellScoped.subst_avoidsTarget {e s : Expr} {depth hole : Nat}
    (h : e.IsWellScoped depth) (hs : s.IsWellScopedAvoiding depth hole) :
    (e.subst hole s).IsWellScopedAvoiding depth hole := by
  induction e generalizing depth hole s <;>
    simp_all [Expr.subst, Expr.IsWellScoped, Expr.IsWellScopedAvoiding]
  case var n => split <;> simp_all [Expr.IsWellScopedAvoiding]
  case lam body ih => exact ih h (hs.shiftUp_preservesAvoidance (by omega) (by omega))

theorem Expr.IsWellScopedAvoiding.shiftDown_preservesScope {e : Expr} {depth hole : Nat}
    (h : e.IsWellScopedAvoiding (depth + 1) hole) (hh : hole ≤ depth) :
    (e.shift (-1) hole).IsWellScoped depth := by
  induction e generalizing depth hole <;>
    simp_all [Expr.shift, Expr.IsWellScoped, Expr.IsWellScopedAvoiding]
  case var n =>
    simp only [shiftIndex]
    split <;> (try simp_all) <;> omega

theorem Expr.IsWellScoped.betaReduce_preservesScope {body arg : Expr} {depth : Nat}
    (hb : body.IsWellScoped (depth + 1)) (ha : arg.IsWellScoped depth) :
    (body.betaReduce arg).IsWellScoped depth := by
  exact (hb.subst_avoidsTarget
    (ha.shiftUp_avoidsInsertedBinder (Nat.zero_le _))).shiftDown_preservesScope (Nat.zero_le _)

theorem Expr.IsWellScopedAvoiding.isWellScoped {e : Expr} {depth hole : Nat}
    (h : e.IsWellScopedAvoiding depth hole) : e.IsWellScoped depth := by
  induction e generalizing depth hole <;>
    simp_all [Expr.IsWellScopedAvoiding, Expr.IsWellScoped] <;> grind

theorem Expr.IsWellScoped.delay_preservesScope {e : Expr} {depth : Nat} (h : e.IsWellScoped depth) :
    e.delay.IsWellScoped depth := by
  exact (h.shiftUp_avoidsInsertedBinder (Nat.zero_le _)).isWellScoped

end Lot
