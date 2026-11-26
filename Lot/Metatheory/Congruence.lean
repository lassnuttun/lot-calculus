module

public import Lot.Core.Reduction

@[expose] public section

namespace Lot

namespace IsHeadReduction

theorem appLeft {f f' : Expr} (a : Expr) (h : IsHeadReduction f f') :
    IsHeadReduction (.app f a) (.app f' a) := by
  cases h with | context H h => exact .context (.appLeft H a) h

theorem appRight (f : Expr) (hf : IsSingle f) {a a' : Expr}
    (h : IsHeadReduction a a') : IsHeadReduction (.app f a) (.app f a') := by
  cases h with | context H h => exact .context (.appRight f hf H) h

theorem fixBody {e e' : Expr} (h : IsHeadReduction e e') :
    IsHeadReduction (.fix e) (.fix e') := by
  cases h with | context H h => exact .context (.fixBody H) h

theorem choiceLeft {a a' : Expr} (b : Expr) (h : IsHeadReduction a a') :
    IsHeadReduction (.choice a b) (.choice a' b) := by
  cases h with | context H h => exact .context (.choiceLeft H b) h

theorem splitBody {e e' : Expr} (f g : Expr) (h : IsHeadReduction e e') :
    IsHeadReduction (.split e f g) (.split e' f g) := by
  cases h with | context H h => exact .context (.splitBody H f g) h

theorem consLeft {h h' : Expr} (t : Expr) (s : IsHeadReduction h h') :
    IsHeadReduction (.cons h t) (.cons h' t) := by
  cases s with | context H s => exact .context (.consLeft H t) s

theorem consRight (h : Expr) (hh : IsSingle h) {t t' : Expr}
    (s : IsHeadReduction t t') : IsHeadReduction (.cons h t) (.cons h t') := by
  cases s with | context H s => exact .context (.consRight h hh H) s

theorem tupleCaseBody {e e' : Expr} (f g : Expr) (h : IsHeadReduction e e') :
    IsHeadReduction (.tupleCase e f g) (.tupleCase e' f g) := by
  cases h with | context H h => exact .context (.tupleCaseBody H f g) h

theorem indexLeft {e e' : Expr} (i : Expr) (h : IsHeadReduction e e') :
    IsHeadReduction (.index e i) (.index e' i) := by
  cases h with | context H h => exact .context (.indexLeft H i) h

theorem indexRight (e : Expr) (he : IsSingle e) {i i' : Expr}
    (h : IsHeadReduction i i') : IsHeadReduction (.index e i) (.index e i') := by
  cases h with | context H h => exact .context (.indexRight e he H) h

theorem intOpLeft (op : IntOp) {e e' : Expr} (b : Expr)
    (h : IsHeadReduction e e') : IsHeadReduction (.intOp op e b) (.intOp op e' b) := by
  cases h with | context H h => exact .context (.intOpLeft op H b) h

theorem intOpRight (op : IntOp) (a : Expr) (ha : IsSingle a) {e e' : Expr}
    (h : IsHeadReduction e e') : IsHeadReduction (.intOp op a e) (.intOp op a e') := by
  cases h with | context H h => exact .context (.intOpRight op a ha H) h

end IsHeadReduction

namespace IsReduction

theorem choiceRight (a : Expr) (ha : IsSingle a) {b b' : Expr}
    (h : IsReduction b b') : IsReduction (.choice a b) (.choice a b') := by
  cases h with
  | context R h => exact .context (.choiceRight a ha R) h
  | choiceFail R v => exact .choiceFail (.choiceRight a ha R) v

end IsReduction

end Lot
