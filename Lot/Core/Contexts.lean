module

public import Lot.Core.Forms

@[expose] public section

namespace Lot

inductive HeadCtx where
  | hole
  | appLeft : HeadCtx → Expr → HeadCtx
  | appRight : (v : Expr) → IsSingle v → HeadCtx → HeadCtx
  | fixBody : HeadCtx → HeadCtx
  | indexLeft : HeadCtx → Expr → HeadCtx
  | indexRight : (v : Expr) → IsSingle v → HeadCtx → HeadCtx
  | intOpLeft : IntOp → HeadCtx → Expr → HeadCtx
  | intOpRight : IntOp → (v : Expr) → IsSingle v → HeadCtx → HeadCtx
  | choiceLeft : HeadCtx → Expr → HeadCtx
  | splitBody : HeadCtx → Expr → Expr → HeadCtx
  | consLeft : HeadCtx → Expr → HeadCtx
  | consRight : (v : Expr) → IsSingle v → HeadCtx → HeadCtx
  | tupleCaseBody : HeadCtx → Expr → Expr → HeadCtx
  deriving Repr

def HeadCtx.plug : HeadCtx → Expr → Expr
  | .hole, e => e
  | .appLeft c a, e => .app (c.plug e) a
  | .appRight v _ c, e => .app v (c.plug e)
  | .fixBody c, e => .fix (c.plug e)
  | .indexLeft c i, e => .index (c.plug e) i
  | .indexRight v _ c, e => .index v (c.plug e)
  | .intOpLeft op c e₂, e => .intOp op (c.plug e) e₂
  | .intOpRight op v _ c, e => .intOp op v (c.plug e)
  | .choiceLeft c b, e => .choice (c.plug e) b
  | .splitBody c f g, e => .split (c.plug e) f g
  | .consLeft c t, e => .cons (c.plug e) t
  | .consRight h _ c, e => .cons h (c.plug e)
  | .tupleCaseBody c f g, e => .tupleCase (c.plug e) f g

inductive ValueCtx where
  | hole
  | choiceRight : (v : Expr) → IsSingle v → ValueCtx → ValueCtx
  deriving Repr

def ValueCtx.plug : ValueCtx → Expr → Expr
  | .hole, e => e
  | .choiceRight v _ c, e => .choice v (c.plug e)

end Lot
