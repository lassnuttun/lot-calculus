module

public import Std

@[expose] public section

namespace Lot

inductive IntOp where
  | add | sub | mul              -- +  -  *
  | eq | ne | lt | le | gt | ge  -- ==  ≠  <  ≤  >  ≥

mutual
  inductive Value where
    | unit : Value           -- ()
    | int : Int → Value      -- n
    | lam : Expr → Value     -- λx. e
    | tuple : Tuple → Value  -- [v₁, …, vₙ]
    | loc : Nat → Value      -- ℓ

  inductive Tuple where
    | nil : Tuple                   -- []
    | cons : Value → Tuple → Tuple  -- [v, v₁, …, vₙ]

  inductive Expr where
    | val : Value → Expr                                   -- v
    | var : Nat → Expr                                     -- x
    | app : Expr → Expr → Expr                             -- e₁ e₂
    | fix : Expr → Expr                                    -- fix e
    | intOp : IntOp → Expr → Expr → Expr                   -- e₁ ⊕ e₂
    | index : Expr → Expr → Expr                           -- e₁[e₂]
    | fail : Expr                                          -- fail
    | choice : Expr → Expr → Expr                          -- e₁ | e₂
    | split : Expr → Expr → Expr → Expr                    -- split e f g
    | cons : Expr → Expr → Expr                            -- e₁ :: e₂
    | ref : Expr → Expr                                    -- ref e
    | deref : Expr → Expr                                  -- !e
    | assign : Expr → Expr → Expr                          -- e₁ := e₂
    -- These two arise only during evaluation, never in a program that is statically type-checked.
    | choiceSaved : List Value → Expr → Expr → Expr        -- e₁ |⟨σ₀⟩ e₂
    | splitSaved : List Value → Expr → Expr → Expr → Expr  -- split⟨σ₀⟩ e f g
end

abbrev Store := List Value

abbrev Expr.unit : Expr := .val .unit
abbrev Expr.int (n : Int) : Expr := .val (.int n)
abbrev Expr.lam (body : Expr) : Expr := .val (.lam body)
abbrev Expr.tuple (t : Tuple) : Expr := .val (.tuple t)
abbrev Expr.nil : Expr := .tuple .nil
abbrev Expr.loc (ℓ : Nat) : Expr := .val (.loc ℓ)

abbrev Expr.id : Expr := .lam (.var 0)

end Lot
