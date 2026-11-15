module

public import Lot.Core.Syntax

@[expose] public section

namespace Lot

mutual
  inductive IsSingle : Expr → Prop where
    | unit : IsSingle .unit
    | int (n : Int) : IsSingle (.int n)
    | lam (body : Expr) : IsSingle (.lam body)
    | tuple {e : Expr} : IsTupleValue e → IsSingle e
  inductive IsTupleValue : Expr → Prop where
    | nil : IsTupleValue .nil
    | cons {h t : Expr} : IsSingle h → IsTupleValue t → IsTupleValue (.cons h t)
end

inductive IsHeadForm : Expr → Prop where
  | fail : IsHeadForm .fail
  | single {v} : IsSingle v → IsHeadForm v
  | choice {v} (tail) : IsSingle v → IsHeadForm (.choice v tail)

inductive IsSuccess : Expr → Prop where
  | single {v} : IsSingle v → IsSuccess v
  | choice {v tail} : IsSingle v → IsSuccess tail → IsSuccess (.choice v tail)

inductive IsValue : Expr → Prop where
  | fail : IsValue .fail
  | success {v} : IsSuccess v → IsValue v

abbrev Single := { e : Expr // IsSingle e }

abbrev TupleValue := { e : Expr // IsTupleValue e }

def Single.unit : Single := ⟨.unit, .unit⟩

def Single.int (n : Int) : Single := ⟨.int n, .int n⟩

def Single.lam (body : Expr) : Single := ⟨.lam body, .lam body⟩

def TupleValue.nil : TupleValue := ⟨.nil, .nil⟩

def TupleValue.cons (head : Single) (tail : TupleValue) : TupleValue :=
  ⟨.cons head tail, .cons head.property tail.property⟩

def TupleValue.toSingle (t : TupleValue) : Single := ⟨t, .tuple t.property⟩

end Lot
