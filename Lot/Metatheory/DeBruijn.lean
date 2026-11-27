module

public import Lot.Core.Reduction
public import Lot.Metatheory.Induction

@[expose] public section
namespace Lot

mutual
  def Expr.IsWellScopedAvoiding (depth hole : Nat) : Expr → Prop
    | .val v => v.IsWellScopedAvoiding depth hole
    | .var n => n < depth ∧ n ≠ hole
    | .app a b | .index a b | .intOp _ a b | .choice a b | .cons a b =>
        a.IsWellScopedAvoiding depth hole ∧ b.IsWellScopedAvoiding depth hole
    | .fix a | .ref a | .deref a => a.IsWellScopedAvoiding depth hole
    | .assign a b => a.IsWellScopedAvoiding depth hole ∧ b.IsWellScopedAvoiding depth hole
    | .split a b c | .tupleCase a b c =>
        a.IsWellScopedAvoiding depth hole ∧ b.IsWellScopedAvoiding depth hole ∧
          c.IsWellScopedAvoiding depth hole
    | .fail => True
    | .choiceSaved (σ₀ : Store) a b =>
        σ₀.IsClosed ∧
          a.IsWellScopedAvoiding depth hole ∧ b.IsWellScopedAvoiding depth hole
    | .splitSaved (σ₀ : Store) a b c =>
        σ₀.IsClosed ∧ a.IsWellScopedAvoiding depth hole ∧
          b.IsWellScopedAvoiding depth hole ∧ c.IsWellScopedAvoiding depth hole

  def Value.IsWellScopedAvoiding (depth hole : Nat) : Value → Prop
    | .unit | .int _ | .loc _ => True
    | .lam b => b.IsWellScopedAvoiding (depth + 1) (hole + 1)
    | .tuple t => t.IsWellScopedAvoiding depth hole

  def Tuple.IsWellScopedAvoiding (depth hole : Nat) : Tuple → Prop
    | .nil => True
    | .cons v t => v.IsWellScopedAvoiding depth hole ∧ t.IsWellScopedAvoiding depth hole
end

theorem Expr.IsWellScoped.shiftUp_avoidsInsertedBinder {e : Expr} {depth cutoff : Nat}
    (h : e.IsWellScoped depth) (hc : cutoff ≤ depth) :
    (e.shift 1 cutoff).IsWellScopedAvoiding (depth + 1) cutoff := by
  induction e generalizing depth cutoff with
  | var n =>
    simp only [Expr.shift, Expr.IsWellScoped, Expr.IsWellScopedAvoiding, shiftIndex,
      Int.ofNat_eq_natCast] at h ⊢
    split <;> omega
  | _ =>
    simp_all [Expr.shift, Value.shift, Tuple.shift,
      Expr.IsWellScoped, Value.IsWellScoped, Tuple.IsWellScoped,
      Expr.IsWellScopedAvoiding, Value.IsWellScopedAvoiding, Tuple.IsWellScopedAvoiding]

theorem Expr.IsWellScopedAvoiding.shiftUp_preservesAvoidance {e : Expr} {depth hole cutoff : Nat}
    (h : e.IsWellScopedAvoiding depth hole) (hc : cutoff ≤ depth) (hh : cutoff ≤ hole) :
    (e.shift 1 cutoff).IsWellScopedAvoiding (depth + 1) (hole + 1) := by
  induction e generalizing depth hole cutoff with
  | var n =>
    simp only [Expr.shift, Expr.IsWellScopedAvoiding, shiftIndex, Int.ofNat_eq_natCast] at h ⊢
    split <;> omega
  | _ =>
    simp_all [Expr.shift, Value.shift, Tuple.shift,
      Expr.IsWellScopedAvoiding, Value.IsWellScopedAvoiding, Tuple.IsWellScopedAvoiding]

theorem Expr.IsWellScoped.subst_avoidsTarget {e s : Expr} {depth hole : Nat}
    (h : e.IsWellScoped depth) (hs : s.IsWellScopedAvoiding depth hole) :
    (e.subst hole s).IsWellScopedAvoiding depth hole := by
  induction e generalizing depth hole s with
  | var n =>
    simp only [Expr.subst, Expr.IsWellScoped] at h ⊢
    split <;> simp_all [Expr.IsWellScopedAvoiding]
  | lam body ih =>
    simp only [Expr.subst, Value.subst, Expr.IsWellScoped, Value.IsWellScoped,
      Expr.IsWellScopedAvoiding, Value.IsWellScopedAvoiding] at h ⊢
    exact ih h (hs.shiftUp_preservesAvoidance (by omega) (by omega))
  | _ =>
    simp_all [Expr.subst, Value.subst, Tuple.subst,
      Expr.IsWellScoped, Value.IsWellScoped, Tuple.IsWellScoped,
      Expr.IsWellScopedAvoiding, Value.IsWellScopedAvoiding, Tuple.IsWellScopedAvoiding]

theorem Expr.IsWellScopedAvoiding.shiftDown_preservesScope {e : Expr} {depth hole : Nat}
    (h : e.IsWellScopedAvoiding (depth + 1) hole) (hh : hole ≤ depth) :
    (e.shift (-1) hole).IsWellScoped depth := by
  induction e generalizing depth hole with
  | var n =>
    simp only [Expr.shift, Expr.IsWellScoped, Expr.IsWellScopedAvoiding, shiftIndex,
      Int.ofNat_eq_natCast] at h ⊢
    split <;> omega
  | _ =>
    simp_all [Expr.shift, Value.shift, Tuple.shift,
      Expr.IsWellScoped, Value.IsWellScoped, Tuple.IsWellScoped,
      Expr.IsWellScopedAvoiding, Value.IsWellScopedAvoiding, Tuple.IsWellScopedAvoiding]

theorem Expr.IsWellScoped.betaReduce_preservesScope {body arg : Expr} {depth : Nat}
    (hb : body.IsWellScoped (depth + 1)) (ha : arg.IsWellScoped depth) :
    (body.betaReduce arg).IsWellScoped depth :=
  (hb.subst_avoidsTarget
    (ha.shiftUp_avoidsInsertedBinder (Nat.zero_le _))).shiftDown_preservesScope (Nat.zero_le _)

theorem Expr.IsWellScopedAvoiding.isWellScoped {e : Expr} {depth hole : Nat}
    (h : e.IsWellScopedAvoiding depth hole) : e.IsWellScoped depth := by
  induction e generalizing depth hole <;>
    simp_all [Expr.IsWellScopedAvoiding, Value.IsWellScopedAvoiding, Tuple.IsWellScopedAvoiding,
      Expr.IsWellScoped, Value.IsWellScoped, Tuple.IsWellScoped] <;>
    grind

theorem Expr.IsWellScoped.delay_preservesScope {e : Expr} {depth : Nat} (h : e.IsWellScoped depth) :
    e.delay.IsWellScoped depth :=
  (h.shiftUp_avoidsInsertedBinder (Nat.zero_le _)).isWellScoped

end Lot
