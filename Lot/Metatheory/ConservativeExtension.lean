module

public import Lot.Core.Reduction

@[expose] public section

namespace Lot

inductive Expr.IsPureLambda : Expr → Prop where
  | var (n : Nat) : IsPureLambda (.var n)
  | lam {body : Expr} : IsPureLambda body → IsPureLambda (.lam body)
  | app {f a : Expr} : IsPureLambda f → IsPureLambda a → IsPureLambda (.app f a)

inductive IsLambdaReduction : Expr → Expr → Prop where
  | beta (body arg : Expr) :
      IsLambdaReduction (.app (.lam body) (.lam arg)) (body.betaReduce (.lam arg))
  | appLeft {f f' : Expr} (a : Expr) :
      IsLambdaReduction f f' → IsLambdaReduction (.app f a) (.app f' a)
  | appRight (body : Expr) {a a' : Expr} :
      IsLambdaReduction a a' →
        IsLambdaReduction (.app (.lam body) a) (.app (.lam body) a')

abbrev IsLambdaMultiReduction := Relation.ReflTransGen IsLambdaReduction

theorem IsMultiReduction.conservativeExtension {e e' : Expr} (he : e.IsPureLambda) :
    IsMultiReduction e e' ↔ IsLambdaMultiReduction e e' := by
  sorry

end Lot
