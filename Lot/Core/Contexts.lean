module

public import Lot.Core.Forms

@[expose] public section

namespace Lot

inductive HeadCtx where
  | hole
  | appLeft : HeadCtx → Expr → HeadCtx
  | appRight : Value → HeadCtx → HeadCtx
  | fixBody : HeadCtx → HeadCtx
  | indexLeft : HeadCtx → Expr → HeadCtx
  | indexRight : Value → HeadCtx → HeadCtx
  | intOpLeft : IntOp → HeadCtx → Expr → HeadCtx
  | intOpRight : IntOp → Value → HeadCtx → HeadCtx
  | choiceLeft : HeadCtx → Expr → HeadCtx
  | splitBody : HeadCtx → Expr → Expr → HeadCtx
  | consLeft : HeadCtx → Expr → HeadCtx
  | consRight : Value → HeadCtx → HeadCtx
  | tupleCaseBody : HeadCtx → Expr → Expr → HeadCtx

def HeadCtx.plug : HeadCtx → Expr → Expr
  | .hole, e => e
  | .appLeft c a, e => .app (c.plug e) a
  | .appRight v c, e => .app (.val v) (c.plug e)
  | .fixBody c, e => .fix (c.plug e)
  | .indexLeft c i, e => .index (c.plug e) i
  | .indexRight v c, e => .index (.val v) (c.plug e)
  | .intOpLeft op c e₂, e => .intOp op (c.plug e) e₂
  | .intOpRight op v c, e => .intOp op (.val v) (c.plug e)
  | .choiceLeft c b, e => .choice (c.plug e) b
  | .splitBody c f g, e => .split (c.plug e) f g
  | .consLeft c t, e => .cons (c.plug e) t
  | .consRight v c, e => .cons (.val v) (c.plug e)
  | .tupleCaseBody c f g, e => .tupleCase (c.plug e) f g

inductive ValueCtx where
  | hole
  | choiceRight : Value → ValueCtx → ValueCtx

def ValueCtx.plug : ValueCtx → Expr → Expr
  | .hole, e => e
  | .choiceRight v c, e => .choice (.val v) (c.plug e)

end Lot
