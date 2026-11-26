module

public import Lot.Core.Reduction
public import Lot.Evaluation.Forms

@[expose] public section

namespace Lot

def Expr.localStep : Expr → Option Expr
  | .choice .fail b => some b
  | .choice (.choice v a) b =>
      if v.isSingle then some (.choice v (.choice a b)) else none
  | .app .fail _ => some .fail
  | .app (.choice v f) a =>
      if v.isSingle then some (.choice (.app v a) (.app f a)) else none
  | .app v .fail =>
      if v.isSingle then some .fail else none
  | .app v (.choice a b) =>
      if v.isSingle && a.isSingle then some (.choice (.app v a) (.app v b)) else none
  | .app (.lam body) a =>
      if a.isSingle then some (body.betaReduce a) else none
  | .fix .fail => some .fail
  | .fix (.choice v t) =>
      if v.isSingle then some (.choice (.fix v) (.fix t)) else none
  | .fix (.lam body) => some (body.betaReduce (.fix (.lam body)))
  | .intOp _ .fail _ => some .fail
  | .intOp op (.choice v t) e =>
      if v.isSingle then some (.choice (.intOp op v e) (.intOp op t e)) else none
  | .intOp _ v .fail =>
      if v.isSingle then some .fail else none
  | .intOp op v (.choice w t) =>
      if v.isSingle && w.isSingle then some (.choice (.intOp op v w) (.intOp op v t)) else none
  | .intOp op (.int a) (.int b) => some (op.eval a b)
  | .index .fail _ => some .fail
  | .index (.choice v t) i =>
      if v.isSingle then some (.choice (.index v i) (.index t i)) else none
  | .index v .fail =>
      if v.isSingle then some .fail else none
  | .index v (.choice i t) =>
      if v.isSingle && i.isSingle then some (.choice (.index v i) (.index v t)) else none
  | .index t (.int (.negSucc _)) =>
      if t.isTupleValue then some .fail else none
  | .index .nil (.int (.ofNat _)) => some .fail
  | .index (.cons h t) (.int (.ofNat 0)) =>
      if h.isSingle && t.isTupleValue then some h else none
  | .index (.cons h t) (.int (.ofNat (n + 1))) =>
      if h.isSingle && t.isTupleValue then some (.index t (.int (.ofNat n))) else none
  | .split .fail f _ => some f.force
  | .split (.choice v e) _ g =>
      if v.isSingle then some (.app (.app g v) e.delay) else none
  | .split v _ g =>
      if v.isSingle then some (.app (.app g v) Expr.fail.delay) else none
  | .cons .fail _ => some .fail
  | .cons (.choice h hs) t =>
      if h.isSingle then some (.choice (.cons h t) (.cons hs t)) else none
  | .cons h .fail =>
      if h.isSingle then some .fail else none
  | .cons h (.choice t ts) =>
      if h.isSingle && t.isSingle then some (.choice (.cons h t) (.cons h ts)) else none
  | .tupleCase .fail _ _ => some .fail
  | .tupleCase (.choice v t) f g =>
      if v.isSingle then some (.choice (.tupleCase v f g) (.tupleCase t f g)) else none
  | .tupleCase .nil f _ => some f.force
  | .tupleCase (.cons h t) _ g =>
      if h.isSingle && t.isTupleValue then some (.app (.app g h) t) else none
  | _ => none

def Expr.headStep (e : Expr) : Option Expr :=
  match e with
  | .app f a =>
      match f.headStep with
      | some f' => some (.app f' a)
      | none => if f.isSingle then
          match a.headStep with
          | some a' => some (.app f a')
          | none => e.localStep
        else e.localStep
  | .fix a =>
      match a.headStep with
      | some a' => some (.fix a')
      | none => e.localStep
  | .index t i =>
      match t.headStep with
      | some t' => some (.index t' i)
      | none => if t.isSingle then
          match i.headStep with
          | some i' => some (.index t i')
          | none => e.localStep
        else e.localStep
  | .intOp op a b =>
      match a.headStep with
      | some a' => some (.intOp op a' b)
      | none => if a.isSingle then
          match b.headStep with
          | some b' => some (.intOp op a b')
          | none => e.localStep
        else e.localStep
  | .cons h t =>
      match h.headStep with
      | some h' => some (.cons h' t)
      | none => if h.isSingle then
          match t.headStep with
          | some t' => some (.cons h t')
          | none => e.localStep
        else e.localStep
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
    | .choice v t => if v.isSingle then
        match t with
        | .fail => some v
        | _ => t.step.map (.choice v)
      else none
    | _ => none

end Lot
