module

public import Lot.Core.DeBruijn
public import Lot.Core.Contexts
public import Mathlib.Logic.Relation

@[expose] public section

namespace Lot

inductive IsHeadForm : Expr → Prop where
  | fail : IsHeadForm .fail
  | value (v) : IsHeadForm (.val v)
  | choice (v tail) : IsHeadForm (.choice (.val v) tail)

inductive IsResult : Expr → Prop where
  | fail : IsResult .fail
  | value (v) : IsResult (.val v)
  | choice (v) {tail} : IsResult tail → IsResult (.choice (.val v) tail)

def Expr.betaReduce (body : Expr) (arg : Value) : Expr :=
  (body.subst 0 ((Expr.val arg).shift 1 0)).shift (-1) 0

inductive IsLocalReduction : Expr → Expr → Prop where
  | choiceFail (e) : IsLocalReduction (.choice .fail e) e
  | choiceExpose (v : Value) (a b : Expr) :
      IsLocalReduction (.choice (.choice (.val v) a) b) (.choice (.val v) (.choice a b))
  | appFail (a) : IsLocalReduction (.app .fail a) .fail
  | appFunctions (v : Value) (f a : Expr) :
      IsLocalReduction (.app (.choice (.val v) f) a)
        (.choice (.app (.val v) a) (.app f a))
  | argFail (v : Value) : IsLocalReduction (.app (.val v) .fail) .fail
  | appArguments (v arg : Value) (a : Expr) :
      IsLocalReduction (.app (.val v) (.choice (.val arg) a))
        (.choice (.app (.val v) (.val arg)) (.app (.val v) a))
  | beta (body : Expr) (arg : Value) :
      IsLocalReduction (.app (.val (.lam body)) (.val arg)) (body.betaReduce arg)
  | splitFail (f g) : IsLocalReduction (.split .fail f g) (.app f (.val .id))
  | splitValue (v : Value) (f g : Expr) :
      IsLocalReduction (.split (.val v) f g) (.app (.app g (.val v)) (.val (.lam .fail)))
  | splitChoice (v : Value) (e f g : Expr) :
      IsLocalReduction (.split (.choice (.val v) e) f g)
        (.app (.app g (.val v)) (.val (.lam (e.shift 1 0))))

inductive IsHeadReduction : Expr → Expr → Prop where
  | context (H : HeadCtx) {e e'} :
      IsLocalReduction e e' → IsHeadReduction (H.plug e) (H.plug e')

inductive IsReduction : Expr → Expr → Prop where
  | context (R : ResultCtx) {e e'} :
      IsHeadReduction e e' → IsReduction (R.plug e) (R.plug e')

abbrev IsMultiReduction := Relation.ReflTransGen IsReduction

end Lot
