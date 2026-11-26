module

public import Lot.Core.DeBruijn
public import Lot.Core.Contexts
public import Mathlib.Logic.Relation

@[expose] public section

namespace Lot

def Expr.betaReduce (body arg : Expr) : Expr :=
  (body.subst 0 (arg.shift 1 0)).shift (-1) 0

def IntOp.eval (op : IntOp) (a b : Int) : Expr :=
  match op with
  | .add => .int (a + b)
  | .sub => .int (a - b)
  | .mul => .int (a * b)
  | .eq => if a = b then .int a else .fail
  | .ne => if a ≠ b then .int a else .fail
  | .lt => if a < b then .int a else .fail
  | .le => if a ≤ b then .int a else .fail
  | .gt => if a > b then .int a else .fail
  | .ge => if a ≥ b then .int a else .fail

inductive IsLocalReduction : Expr → Expr → Prop where
  | choiceFail (e) : IsLocalReduction (.choice .fail e) e
  | choiceExpose (v : Single) (a b : Expr) :
      IsLocalReduction (.choice (.choice v a) b) (.choice v (.choice a b))
  | appFail (a) : IsLocalReduction (.app .fail a) .fail
  | appFunctions (v : Single) (f a : Expr) :
      IsLocalReduction (.app (.choice v f) a)
        (.choice (.app v a) (.app f a))
  | argFail (v : Single) :
      IsLocalReduction (.app v .fail) .fail
  | appArguments (v arg : Single) (a : Expr) :
      IsLocalReduction (.app v (.choice arg a))
        (.choice (.app v arg) (.app v a))
  | beta (body : Expr) (arg : Single) :
      IsLocalReduction (.app (.lam body) arg) (body.betaReduce arg)
  | fixFail : IsLocalReduction (.fix .fail) .fail
  | fixChoices (v : Single) (tail : Expr) :
      IsLocalReduction (.fix (.choice v tail)) (.choice (.fix v) (.fix tail))
  | fixUnfold (body : Expr) :
      IsLocalReduction (.fix (.lam body)) (body.betaReduce (.fix (.lam body)))
  | intOpLeftFail (op : IntOp) (e : Expr) :
      IsLocalReduction (.intOp op .fail e) .fail
  | intOpLeftChoices (op : IntOp) (v : Single) (tail e : Expr) :
      IsLocalReduction (.intOp op (.choice v tail) e)
        (.choice (.intOp op v e) (.intOp op tail e))
  | intOpRightFail (op : IntOp) (v : Single) :
      IsLocalReduction (.intOp op v .fail) .fail
  | intOpRightChoices (op : IntOp) (v w : Single) (tail : Expr) :
      IsLocalReduction (.intOp op v (.choice w tail))
        (.choice (.intOp op v w) (.intOp op v tail))
  | intOpEval (op : IntOp) (a b : Int) :
      IsLocalReduction (.intOp op (.int a) (.int b)) (op.eval a b)
  | indexTupleFail (i : Expr) : IsLocalReduction (.index .fail i) .fail
  | indexTupleChoices (v : Single) (tail i : Expr) :
      IsLocalReduction (.index (.choice v tail) i)
        (.choice (.index v i) (.index tail i))
  | indexPositionFail (v : Single) : IsLocalReduction (.index v .fail) .fail
  | indexPositionChoices (v i : Single) (tail : Expr) :
      IsLocalReduction (.index v (.choice i tail))
        (.choice (.index v i) (.index v tail))
  | indexNegative (t : TupleValue) (n : Nat) :
      IsLocalReduction (.index t (.int (-(Int.ofNat n + 1)))) .fail
  | indexEmpty (n : Nat) :
      IsLocalReduction (.index .nil (.int (Int.ofNat n))) .fail
  | indexZero (head : Single) (tail : TupleValue) :
      IsLocalReduction (.index (.cons head tail) (.int 0)) head
  | indexSucc (head : Single) (tail : TupleValue) (n : Nat) :
      IsLocalReduction (.index (.cons head tail) (.int (Int.ofNat (n + 1))))
        (.index tail (.int (Int.ofNat n)))
  | splitFail (f g) : IsLocalReduction (.split .fail f g) f.force
  | splitSingle (v : Single) (f g : Expr) :
      IsLocalReduction (.split v f g) (.app (.app g v) Expr.fail.delay)
  | splitChoice (v : Single) (e f g : Expr) :
      IsLocalReduction (.split (.choice v e) f g)
        (.app (.app g v) e.delay)
  | consFail (tail : Expr) : IsLocalReduction (.cons .fail tail) .fail
  | consHeads (head : Single) (heads tail : Expr) :
      IsLocalReduction (.cons (.choice head heads) tail)
        (.choice (.cons head tail) (.cons heads tail))
  | consTailFail (head : Single) :
      IsLocalReduction (.cons head .fail) .fail
  | consTails (head tail : Single) (tails : Expr) :
      IsLocalReduction (.cons head (.choice tail tails))
        (.choice (.cons head tail) (.cons head tails))
  | tupleCaseFail (f g : Expr) : IsLocalReduction (.tupleCase .fail f g) .fail
  | tupleCaseChoices (v : Single) (tail f g : Expr) :
      IsLocalReduction (.tupleCase (.choice v tail) f g)
        (.choice (.tupleCase v f g) (.tupleCase tail f g))
  | tupleCaseEmpty (f g : Expr) :
      IsLocalReduction (.tupleCase .nil f g) f.force
  | tupleCaseCons (head : Single) (tail : TupleValue) (f g : Expr) :
      IsLocalReduction (.tupleCase (.cons head tail) f g)
        (.app (.app g head) tail)

inductive IsHeadReduction : Expr → Expr → Prop where
  | context (H : HeadCtx) {e e'} :
      IsLocalReduction e e' → IsHeadReduction (H.plug e) (H.plug e')

inductive IsReduction : Expr → Expr → Prop where
  | context (R : ValueCtx) {e e'} :
      IsHeadReduction e e' → IsReduction (R.plug e) (R.plug e')
  | choiceFail (R : ValueCtx) (v : Single) :
      IsReduction (R.plug (.choice v .fail)) (R.plug v)

abbrev IsMultiReduction := Relation.ReflTransGen IsReduction

end Lot
