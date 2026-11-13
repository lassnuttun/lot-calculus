module

public import Lot.Core.DeBruijn
public import Lot.Core.Contexts
public import Mathlib.Logic.Relation

@[expose] public section

namespace Lot

inductive IsHeadForm : Expr → Prop where
  | fail : IsHeadForm .fail
  | atom (v) : IsHeadForm (.atom v)
  | choice (v tail) : IsHeadForm (.choice (.atom v) tail)

inductive IsValue : Expr → Prop where
  | fail : IsValue .fail
  | atom (v) : IsValue (.atom v)
  | choice (v) {tail} : IsValue tail → IsValue (.choice (.atom v) tail)

def Expr.betaReduce (body : Expr) (arg : Atom) : Expr :=
  (body.subst 0 ((Expr.atom arg).shift 1 0)).shift (-1) 0

inductive IsLocalReduction : Expr → Expr → Prop where
  | choiceFail (e) : IsLocalReduction (.choice .fail e) e
  | choiceExpose (v : Atom) (a b : Expr) :
      IsLocalReduction (.choice (.choice (.atom v) a) b) (.choice (.atom v) (.choice a b))
  | appFail (a) : IsLocalReduction (.app .fail a) .fail
  | appFunctions (v : Atom) (f a : Expr) :
      IsLocalReduction (.app (.choice (.atom v) f) a)
        (.choice (.app (.atom v) a) (.app f a))
  | argFail (v : Atom) : IsLocalReduction (.app (.atom v) .fail) .fail
  | appArguments (v arg : Atom) (a : Expr) :
      IsLocalReduction (.app (.atom v) (.choice (.atom arg) a))
        (.choice (.app (.atom v) (.atom arg)) (.app (.atom v) a))
  | beta (body : Expr) (arg : Atom) :
      IsLocalReduction (.app (.atom (.lam body)) (.atom arg)) (body.betaReduce arg)
  | splitFail (f g) : IsLocalReduction (.split .fail f g) (.app f (.atom .id))
  | splitAtom (v : Atom) (f g : Expr) :
      IsLocalReduction (.split (.atom v) f g) (.app (.app g (.atom v)) (.atom (.lam .fail)))
  | splitChoice (v : Atom) (e f g : Expr) :
      IsLocalReduction (.split (.choice (.atom v) e) f g)
        (.app (.app g (.atom v)) (.atom (.lam (e.shift 1 0))))

inductive IsHeadReduction : Expr → Expr → Prop where
  | context (H : HeadCtx) {e e'} :
      IsLocalReduction e e' → IsHeadReduction (H.plug e) (H.plug e')

inductive IsReduction : Expr → Expr → Prop where
  | context (R : ValueCtx) {e e'} :
      IsHeadReduction e e' → IsReduction (R.plug e) (R.plug e')

abbrev IsMultiReduction := Relation.ReflTransGen IsReduction

end Lot
