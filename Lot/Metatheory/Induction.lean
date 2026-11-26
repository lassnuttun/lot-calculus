module

public import Lot.Core.Syntax

@[expose] public section

namespace Lot

@[induction_eliminator]
theorem Expr.induct {motive : Expr → Prop}
    (unit : motive (.val .unit))
    (int : ∀ n, motive (.val (.int n)))
    (lam : ∀ b, motive b → motive (.val (.lam b)))
    (tupleNil : motive (.val (.tuple .nil)))
    (tupleCons : ∀ v t, motive (.val v) → motive (.val (.tuple t)) →
      motive (.val (.tuple (.cons v t))))
    (var : ∀ n, motive (.var n))
    (app : ∀ a b, motive a → motive b → motive (.app a b))
    (fix : ∀ a, motive a → motive (.fix a))
    (intOp : ∀ op a b, motive a → motive b → motive (.intOp op a b))
    (index : ∀ a b, motive a → motive b → motive (.index a b))
    (fail : motive .fail)
    (choice : ∀ a b, motive a → motive b → motive (.choice a b))
    (split : ∀ a b c, motive a → motive b → motive c → motive (.split a b c))
    (cons : ∀ a b, motive a → motive b → motive (.cons a b))
    (tupleCase : ∀ a b c, motive a → motive b → motive c → motive (.tupleCase a b c)) :
    ∀ e, motive e :=
  @Expr.rec (fun v => motive (.val v)) (fun t => motive (.val (.tuple t))) motive
    unit int (fun b ih => lam b ih) (fun _ ih => ih) tupleNil tupleCons (fun _ ih => ih)
    var app fix intOp index fail choice split cons tupleCase

end Lot
