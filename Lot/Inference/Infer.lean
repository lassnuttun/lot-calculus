module

public import Lot.Inference.Unification

@[expose] public section

namespace Lot

def infer (e : Expr) : Option Ty := do
  let (τ, C, _) ← e.constraints [] 0
  let s ← unify C
  return τ.subst s

end Lot
