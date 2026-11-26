module

public import Lot.Core.Reduction

@[expose] public section

namespace Lot

def Expr.localStep : Expr → Option Expr
  | .choice .fail b => some b
  | .choice (.choice (.val v) a) b => some (.choice (.val v) (.choice a b))
  | .app .fail _ => some .fail
  | .app (.choice (.val v) f) a => some (.choice (.app (.val v) a) (.app f a))
  | .app (.val _) .fail => some .fail
  | .app (.val v) (.choice (.val w) a) =>
      some (.choice (.app (.val v) (.val w)) (.app (.val v) a))
  | .app (.val (.lam body)) (.val w) => some (body.betaReduce (.val w))
  | .fix .fail => some .fail
  | .fix (.choice (.val v) t) => some (.choice (.fix (.val v)) (.fix t))
  | .fix (.val (.lam body)) => some (body.betaReduce (.fix (.lam body)))
  | .intOp _ .fail _ => some .fail
  | .intOp op (.choice (.val v) t) e => some (.choice (.intOp op (.val v) e) (.intOp op t e))
  | .intOp _ (.val _) .fail => some .fail
  | .intOp op (.val v) (.choice (.val w) t) =>
      some (.choice (.intOp op (.val v) (.val w)) (.intOp op (.val v) t))
  | .intOp op (.val (.int a)) (.val (.int b)) => some (op.eval a b)
  | .index .fail _ => some .fail
  | .index (.choice (.val v) t) i => some (.choice (.index (.val v) i) (.index t i))
  | .index (.val _) .fail => some .fail
  | .index (.val v) (.choice (.val w) t) =>
      some (.choice (.index (.val v) (.val w)) (.index (.val v) t))
  | .index (.val (.tuple _)) (.val (.int (.negSucc _))) => some .fail
  | .index (.val (.tuple .nil)) (.val (.int (.ofNat _))) => some .fail
  | .index (.val (.tuple (.cons v _))) (.val (.int (.ofNat 0))) => some (.val v)
  | .index (.val (.tuple (.cons _ t))) (.val (.int (.ofNat (n + 1)))) =>
      some (.index (.tuple t) (.int (Int.ofNat n)))
  | .split .fail f _ => some f.force
  | .split (.val v) _ g => some (.app (.app g (.val v)) Expr.fail.delay)
  | .split (.choice (.val v) e) _ g => some (.app (.app g (.val v)) e.delay)
  | .cons .fail _ => some .fail
  | .cons (.choice (.val v) hs) t => some (.choice (.cons (.val v) t) (.cons hs t))
  | .cons (.val _) .fail => some .fail
  | .cons (.val v) (.choice (.val w) ts) =>
      some (.choice (.cons (.val v) (.val w)) (.cons (.val v) ts))
  | .cons (.val v) (.val (.tuple t)) => some (.tuple (.cons v t))
  | .tupleCase .fail _ _ => some .fail
  | .tupleCase (.choice (.val v) t) f g =>
      some (.choice (.tupleCase (.val v) f g) (.tupleCase t f g))
  | .tupleCase (.val (.tuple .nil)) f _ => some f.force
  | .tupleCase (.val (.tuple (.cons v t))) _ g => some (.app (.app g (.val v)) (.tuple t))
  | _ => none

def Expr.headStep (e : Expr) : Option Expr :=
  match e with
  | .app f a =>
      match f.headStep with
      | some f' => some (.app f' a)
      | none => match f with
        | .val v =>
          match a.headStep with
          | some a' => some (.app (.val v) a')
          | none => e.localStep
        | _ => e.localStep
  | .fix a =>
      match a.headStep with
      | some a' => some (.fix a')
      | none => e.localStep
  | .index t i =>
      match t.headStep with
      | some t' => some (.index t' i)
      | none => match t with
        | .val v =>
          match i.headStep with
          | some i' => some (.index (.val v) i')
          | none => e.localStep
        | _ => e.localStep
  | .intOp op a b =>
      match a.headStep with
      | some a' => some (.intOp op a' b)
      | none => match a with
        | .val v =>
          match b.headStep with
          | some b' => some (.intOp op (.val v) b')
          | none => e.localStep
        | _ => e.localStep
  | .cons h t =>
      match h.headStep with
      | some h' => some (.cons h' t)
      | none => match h with
        | .val v =>
          match t.headStep with
          | some t' => some (.cons (.val v) t')
          | none => e.localStep
        | _ => e.localStep
  | .choice a b =>
      match a.headStep with
      | some a' => some (.choice a' b)
      | none => e.localStep
  | .split a f g =>
      match a.headStep with
      | some a' => some (.split a' f g)
      | none => e.localStep
  | .tupleCase a f g =>
      match a.headStep with
      | some a' => some (.tupleCase a' f g)
      | none => e.localStep
  | _ => none

def Expr.step (e : Expr) : Option Expr :=
  match e.headStep with
  | some e' => some e'
  | none => match e with
    | .choice (.val v) t =>
        match t with
        | .fail => some (.val v)
        | _ => t.step.map (.choice (.val v))
    | _ => none

end Lot
