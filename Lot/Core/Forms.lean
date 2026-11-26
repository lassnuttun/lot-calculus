module

public import Lot.Core.Syntax

@[expose] public section

namespace Lot

inductive IsHeadForm : Expr → Prop where
  | fail : IsHeadForm .fail
  | val (v : Value) : IsHeadForm (.val v)
  | choice (v : Value) (tail : Expr) : IsHeadForm (.choice (.val v) tail)

inductive IsSuccess : Expr → Prop where
  | val (v : Value) : IsSuccess (.val v)
  | choice (v : Value) {tail : Expr} : IsSuccess tail → IsSuccess (.choice (.val v) tail)

inductive IsResult : Expr → Prop where
  | fail : IsResult .fail
  | success {e : Expr} : IsSuccess e → IsResult e

end Lot
