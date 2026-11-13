module

public import Lot.Core.Syntax

@[expose] public section

namespace Lot

inductive HeadCtx where
  | hole
  | appLeft : HeadCtx → Expr → HeadCtx
  | appRight : Atom → HeadCtx → HeadCtx
  | choiceLeft : HeadCtx → Expr → HeadCtx
  | splitBody : HeadCtx → Expr → Expr → HeadCtx
  deriving DecidableEq, Repr

def HeadCtx.plug : HeadCtx → Expr → Expr
  | .hole, e => e
  | .appLeft c a, e => .app (c.plug e) a
  | .appRight v c, e => .app (.atom v) (c.plug e)
  | .choiceLeft c b, e => .choice (c.plug e) b
  | .splitBody c f g, e => .split (c.plug e) f g

inductive ValueCtx where
  | hole
  | choiceRight : Atom → ValueCtx → ValueCtx
  deriving DecidableEq, Repr

def ValueCtx.plug : ValueCtx → Expr → Expr
  | .hole, e => e
  | .choiceRight v c, e => .choice (.atom v) (c.plug e)

end Lot
