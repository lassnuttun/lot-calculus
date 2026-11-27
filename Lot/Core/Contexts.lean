module

public import Lot.Core.Forms

@[expose] public section

namespace Lot

inductive OrdinaryCtx where
  | appFun (e : Expr)                    -- [·] e
  | appArg (v : Value)                   -- v [·]
  | fixArg                               -- fix [·]
  | intOpLeft (op : IntOp) (e : Expr)    -- [·] ⊕ e
  | intOpRight (op : IntOp) (v : Value)  -- v ⊕ [·]
  | indexTuple (e : Expr)                -- [·][e]
  | indexPos (v : Value)                 -- v[[·]]
  | consHead (e : Expr)                  -- [·] :: e
  | consTail (v : Value)                 -- v :: [·]
  | tupleCaseArg (f g : Expr)            -- case [·] of f g
  | refArg                               -- ref [·]
  | derefArg                             -- ![·]
  | assignLoc (e : Expr)                 -- [·] := e
  | assignVal (v : Value)                -- v := [·]

def OrdinaryCtx.plug : OrdinaryCtx → Expr → Expr
  | .appFun e, x => .app x e
  | .appArg v, x => .app (.val v) x
  | .fixArg, x => .fix x
  | .intOpLeft op e, x => .intOp op x e
  | .intOpRight op v, x => .intOp op (.val v) x
  | .indexTuple e, x => .index x e
  | .indexPos v, x => .index (.val v) x
  | .consHead e, x => .cons x e
  | .consTail v, x => .cons (.val v) x
  | .tupleCaseArg f g, x => .tupleCase x f g
  | .refArg, x => .ref x
  | .derefArg, x => .deref x
  | .assignLoc e, x => .assign x e
  | .assignVal v, x => .assign (.val v) x

inductive EvalCtx where
  | hole                                                     -- [·]
  | ordinary (O : OrdinaryCtx) (E : EvalCtx)                 -- O[E]
  | choiceSaved (σ₀ : List Value) (E : EvalCtx) (e : Expr)   -- E |⟨σ₀⟩ e
  | splitSaved (σ₀ : List Value) (E : EvalCtx) (f g : Expr)  -- split⟨σ₀⟩ E f g

def EvalCtx.plug : EvalCtx → Expr → Expr
  | .hole, x => x
  | .ordinary O E, x => O.plug (E.plug x)
  | .choiceSaved σ₀ E e, x => .choiceSaved σ₀ (E.plug x) e
  | .splitSaved σ₀ E f g, x => .splitSaved σ₀ (E.plug x) f g

end Lot
