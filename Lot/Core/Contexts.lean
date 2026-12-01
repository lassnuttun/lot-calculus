module

public import Lot.Core.Forms

@[expose] public section

namespace Lot

/-!
An ordinary operation uses exactly one value of each operand. It cannot use an operand that has no
value (`fail`) or several (a choice); these are handled only by `split` and `|`.

`O` is what waits for a value: the ordinary operations still to be done with it before it reaches
the nearest `split` or `|`. In `split (((1 | 2) + 3) * 5) f g`, the `O` waiting for `1 | 2` is
`([·] + 3) * 5`: add 3, multiply by 5, hand it to the `split`.
-/

inductive OrdinaryCtx where
  | hole                                                   -- [·]
  | appFun (O : OrdinaryCtx) (e : Expr)                    -- O e
  | appArg (v : Value) (O : OrdinaryCtx)                   -- v O
  | fixArg (O : OrdinaryCtx)                               -- fix O
  | intOpLeft (op : IntOp) (O : OrdinaryCtx) (e : Expr)    -- O ⊕ e
  | intOpRight (op : IntOp) (v : Value) (O : OrdinaryCtx)  -- v ⊕ O
  | indexTuple (O : OrdinaryCtx) (e : Expr)                -- O[e]
  | indexPos (v : Value) (O : OrdinaryCtx)                 -- v[O]
  | consHead (O : OrdinaryCtx) (e : Expr)                  -- O :: e
  | consTail (v : Value) (O : OrdinaryCtx)                 -- v :: O
  | refArg (O : OrdinaryCtx)                               -- ref O
  | derefArg (O : OrdinaryCtx)                             -- !O
  | assignLoc (O : OrdinaryCtx) (e : Expr)                 -- O := e
  | assignVal (v : Value) (O : OrdinaryCtx)                -- v := O

def OrdinaryCtx.plug : OrdinaryCtx → Expr → Expr
  | .hole, x => x
  | .appFun O e, x => .app (O.plug x) e
  | .appArg v O, x => .app (.val v) (O.plug x)
  | .fixArg O, x => .fix (O.plug x)
  | .intOpLeft op O e, x => .intOp op (O.plug x) e
  | .intOpRight op v O, x => .intOp op (.val v) (O.plug x)
  | .indexTuple O e, x => .index (O.plug x) e
  | .indexPos v O, x => .index (.val v) (O.plug x)
  | .consHead O e, x => .cons (O.plug x) e
  | .consTail v O, x => .cons (.val v) (O.plug x)
  | .refArg O, x => .ref (O.plug x)
  | .derefArg O, x => .deref (O.plug x)
  | .assignLoc O e, x => .assign (O.plug x) e
  | .assignVal v O, x => .assign (.val v) (O.plug x)

end Lot
