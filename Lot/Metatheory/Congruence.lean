module

public import Lot.Core.Reduction

@[expose] public section

namespace Lot

namespace IsHeadReduction

theorem appLeft {f f' : Expr} (a : Expr) (h : IsHeadReduction f f') :
    IsHeadReduction (.app f a) (.app f' a) := by
  cases h with | context H h => exact .context (.appLeft H a) h

theorem appRight (v : Value) {a a' : Expr}
    (h : IsHeadReduction a a') : IsHeadReduction (.app (.val v) a) (.app (.val v) a') := by
  cases h with | context H h => exact .context (.appRight v H) h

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

theorem consRight (v : Value) {t t' : Expr}
    (s : IsHeadReduction t t') : IsHeadReduction (.cons (.val v) t) (.cons (.val v) t') := by
  cases s with | context H s => exact .context (.consRight v H) s

theorem tupleCaseBody {e e' : Expr} (f g : Expr) (h : IsHeadReduction e e') :
    IsHeadReduction (.tupleCase e f g) (.tupleCase e' f g) := by
  cases h with | context H h => exact .context (.tupleCaseBody H f g) h

theorem indexLeft {e e' : Expr} (i : Expr) (h : IsHeadReduction e e') :
    IsHeadReduction (.index e i) (.index e' i) := by
  cases h with | context H h => exact .context (.indexLeft H i) h

theorem indexRight (v : Value) {i i' : Expr}
    (h : IsHeadReduction i i') : IsHeadReduction (.index (.val v) i) (.index (.val v) i') := by
  cases h with | context H h => exact .context (.indexRight v H) h

theorem intOpLeft (op : IntOp) {e e' : Expr} (b : Expr)
    (h : IsHeadReduction e e') : IsHeadReduction (.intOp op e b) (.intOp op e' b) := by
  cases h with | context H h => exact .context (.intOpLeft op H b) h

theorem intOpRight (op : IntOp) (v : Value) {e e' : Expr}
    (h : IsHeadReduction e e') :
    IsHeadReduction (.intOp op (.val v) e) (.intOp op (.val v) e') := by
  cases h with | context H h => exact .context (.intOpRight op v H) h

end IsHeadReduction

namespace IsReduction

theorem choiceRight (v : Value) {b b' : Expr}
    (h : IsReduction b b') : IsReduction (.choice (.val v) b) (.choice (.val v) b') := by
  cases h with
  | context R h => exact .context (.choiceRight v R) h
  | choiceFail R w => exact .choiceFail (.choiceRight v R) w

end IsReduction

end Lot
