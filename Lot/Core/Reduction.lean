module

public import Lot.Core.DeBruijn
public import Lot.Core.Contexts
public import Mathlib.Logic.Relation

@[expose] public section

namespace Lot

def Expr.betaReduce (body arg : Expr) : Expr :=
  (body.subst 0 (arg.shift 1 0)).shift (-1) 0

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
  | splitFail (f g) : IsLocalReduction (.split .fail f g) (.app f .id)
  | splitSingle (v : Single) (f g : Expr) :
      IsLocalReduction (.split v f g) (.app (.app g v) (.lam .fail))
  | splitChoice (v : Single) (e f g : Expr) :
      IsLocalReduction (.split (.choice v e) f g)
        (.app (.app g v) (.lam (e.shift 1 0)))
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
      IsLocalReduction (.tupleCase .nil f g) (.app f .id)
  | tupleCaseCons (head : Single) (tail : TupleValue) (f g : Expr) :
      IsLocalReduction (.tupleCase (.cons head tail) f g)
        (.app (.app g head) tail)

inductive IsHeadReduction : Expr → Expr → Prop where
  | context (H : HeadCtx) {e e'} :
      IsLocalReduction e e' → IsHeadReduction (H.plug e) (H.plug e')

inductive IsReduction : Expr → Expr → Prop where
  | context (R : ValueCtx) {e e'} :
      IsHeadReduction e e' → IsReduction (R.plug e) (R.plug e')

abbrev IsMultiReduction := Relation.ReflTransGen IsReduction

end Lot
