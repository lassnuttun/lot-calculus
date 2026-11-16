module

public import Lot.Core.Syntax

@[expose] public section

namespace Lot

mutual
  def Expr.isSingle : Expr → Bool
    | .unit | .int _ | .lam _ | .nil => true
    | .cons h t => h.isSingle && t.isTupleValue
    | _ => false

  def Expr.isTupleValue : Expr → Bool
    | .nil => true
    | .cons h t => h.isSingle && t.isTupleValue
    | _ => false
end


end Lot
