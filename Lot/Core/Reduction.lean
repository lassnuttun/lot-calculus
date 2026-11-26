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
  | choiceExpose (v : Value) (a b : Expr) :
      IsLocalReduction (.choice (.choice (.val v) a) b) (.choice (.val v) (.choice a b))
  | appFail (a) : IsLocalReduction (.app .fail a) .fail
  | appFunctions (v : Value) (f a : Expr) :
      IsLocalReduction (.app (.choice (.val v) f) a)
        (.choice (.app (.val v) a) (.app f a))
  | argFail (v : Value) :
      IsLocalReduction (.app (.val v) .fail) .fail
  | appArguments (v w : Value) (a : Expr) :
      IsLocalReduction (.app (.val v) (.choice (.val w) a))
        (.choice (.app (.val v) (.val w)) (.app (.val v) a))
  | beta (body : Expr) (arg : Value) :
      IsLocalReduction (.app (.lam body) (.val arg)) (body.betaReduce (.val arg))
  | fixFail : IsLocalReduction (.fix .fail) .fail
  | fixChoices (v : Value) (tail : Expr) :
      IsLocalReduction (.fix (.choice (.val v) tail)) (.choice (.fix (.val v)) (.fix tail))
  | fixUnfold (body : Expr) :
      IsLocalReduction (.fix (.lam body)) (body.betaReduce (.fix (.lam body)))
  | intOpLeftFail (op : IntOp) (e : Expr) :
      IsLocalReduction (.intOp op .fail e) .fail
  | intOpLeftChoices (op : IntOp) (v : Value) (tail e : Expr) :
      IsLocalReduction (.intOp op (.choice (.val v) tail) e)
        (.choice (.intOp op (.val v) e) (.intOp op tail e))
  | intOpRightFail (op : IntOp) (v : Value) :
      IsLocalReduction (.intOp op (.val v) .fail) .fail
  | intOpRightChoices (op : IntOp) (v w : Value) (tail : Expr) :
      IsLocalReduction (.intOp op (.val v) (.choice (.val w) tail))
        (.choice (.intOp op (.val v) (.val w)) (.intOp op (.val v) tail))
  | intOpEval (op : IntOp) (a b : Int) :
      IsLocalReduction (.intOp op (.int a) (.int b)) (op.eval a b)
  | indexTupleFail (i : Expr) : IsLocalReduction (.index .fail i) .fail
  | indexTupleChoices (v : Value) (tail i : Expr) :
      IsLocalReduction (.index (.choice (.val v) tail) i)
        (.choice (.index (.val v) i) (.index tail i))
  | indexPositionFail (v : Value) : IsLocalReduction (.index (.val v) .fail) .fail
  | indexPositionChoices (v w : Value) (tail : Expr) :
      IsLocalReduction (.index (.val v) (.choice (.val w) tail))
        (.choice (.index (.val v) (.val w)) (.index (.val v) tail))
  | indexNegative (t : Tuple) (n : Nat) :
      IsLocalReduction (.index (.tuple t) (.int (Int.negSucc n))) .fail
  | indexEmpty (n : Nat) :
      IsLocalReduction (.index .nil (.int (Int.ofNat n))) .fail
  | indexZero (v : Value) (t : Tuple) :
      IsLocalReduction (.index (.tuple (.cons v t)) (.int 0)) (.val v)
  | indexSucc (v : Value) (t : Tuple) (n : Nat) :
      IsLocalReduction (.index (.tuple (.cons v t)) (.int (Int.ofNat (n + 1))))
        (.index (.tuple t) (.int (Int.ofNat n)))
  | splitFail (f g) : IsLocalReduction (.split .fail f g) f.force
  | splitValue (v : Value) (f g : Expr) :
      IsLocalReduction (.split (.val v) f g) (.app (.app g (.val v)) Expr.fail.delay)
  | splitChoice (v : Value) (e f g : Expr) :
      IsLocalReduction (.split (.choice (.val v) e) f g)
        (.app (.app g (.val v)) e.delay)
  | consFail (tail : Expr) : IsLocalReduction (.cons .fail tail) .fail
  | consHeads (v : Value) (heads tail : Expr) :
      IsLocalReduction (.cons (.choice (.val v) heads) tail)
        (.choice (.cons (.val v) tail) (.cons heads tail))
  | consTailFail (v : Value) :
      IsLocalReduction (.cons (.val v) .fail) .fail
  | consTails (v w : Value) (tails : Expr) :
      IsLocalReduction (.cons (.val v) (.choice (.val w) tails))
        (.choice (.cons (.val v) (.val w)) (.cons (.val v) tails))
  | consTuple (v : Value) (t : Tuple) :
      IsLocalReduction (.cons (.val v) (.tuple t)) (.tuple (.cons v t))
  | tupleCaseFail (f g : Expr) : IsLocalReduction (.tupleCase .fail f g) .fail
  | tupleCaseChoices (v : Value) (tail f g : Expr) :
      IsLocalReduction (.tupleCase (.choice (.val v) tail) f g)
        (.choice (.tupleCase (.val v) f g) (.tupleCase tail f g))
  | tupleCaseEmpty (f g : Expr) :
      IsLocalReduction (.tupleCase .nil f g) f.force
  | tupleCaseCons (v : Value) (t : Tuple) (f g : Expr) :
      IsLocalReduction (.tupleCase (.tuple (.cons v t)) f g)
        (.app (.app g (.val v)) (.tuple t))

inductive IsHeadReduction : Expr → Expr → Prop where
  | context (H : HeadCtx) {e e'} :
      IsLocalReduction e e' → IsHeadReduction (H.plug e) (H.plug e')

inductive IsReduction : Expr → Expr → Prop where
  | context (R : ValueCtx) {e e'} :
      IsHeadReduction e e' → IsReduction (R.plug e) (R.plug e')
  | choiceFail (R : ValueCtx) (v : Value) :
      IsReduction (R.plug (.choice (.val v) .fail)) (R.plug (.val v))

abbrev IsMultiReduction := Relation.ReflTransGen IsReduction

def Evaluates (e v : Expr) : Prop := IsMultiReduction e v ∧ IsResult v

end Lot
