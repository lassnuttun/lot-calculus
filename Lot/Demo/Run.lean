import Lot.Evaluation
import Lot.Inference
import Lot.Library.Derived
import ProofWidgets.Component.HtmlDisplay

namespace Lot.Demo

open Lean ProofWidgets

/-! ## Documents

Output is built as a `Doc`, rendered as HTML in the infoview and as plain text in a terminal.
-/

inductive Doc where
  | text (s : String)
  | sub (d : Doc)   -- subscript
  | mark (d : Doc)  -- highlighted
  | cat (ds : List Doc)
  deriving Inhabited

instance : Coe String Doc := ⟨.text⟩
instance : Append Doc := ⟨fun a b => .cat [a, b]⟩

partial def Doc.toText : Doc → String
  | .text s => s
  | .sub d => "_" ++ d.toText
  | .mark d => d.toText
  | .cat ds => String.join (ds.map Doc.toText)

def highlight : Json := json% {color: "var(--vscode-charts-orange)", fontWeight: "bold"}
def muted : Json := json% {color: "var(--vscode-descriptionForeground)"}
def bad : Json := json% {color: "var(--vscode-errorForeground)", fontWeight: "bold"}

def span (style : Json) (hs : Array Html) : Html := .element "span" #[("style", style)] hs

partial def Doc.toHtml : Doc → Html
  | .text s => .text s
  | .sub d => .element "sub" #[] #[d.toHtml]
  | .mark d => span highlight #[d.toHtml]
  | .cat ds => .element "span" #[] (ds.map Doc.toHtml).toArray

/-! ## Printing values and types -/

def Tuple.toList : Tuple → List Value
  | .nil => []
  | .cons v t => v :: Tuple.toList t

/-- A result, with functions shown as `<fun>`. -/
partial def Value.show : Value → String
  | .unit => "()"
  | .int n => toString n
  | .lam _ => "<fun>"
  | .tuple t => "[" ++ "; ".intercalate ((Tuple.toList t).map Value.show) ++ "]"
  | .loc ℓ => s!"ℓ{ℓ}"

def Store.show (σ : Store) : String :=
  "{" ++ ", ".intercalate (σ.zipIdx.map fun (v, ℓ) => s!"ℓ{ℓ} ↦ {Value.show v}") ++ "}"

/-- Type variables in order of first occurrence. -/
def Ty.tvars : Ty → List Nat → List Nat
  | .int, acc | .unit, acc => acc
  | .tvar α, acc => if acc.contains α then acc else acc ++ [α]
  | .arrow τ₁ τ₂, acc => Ty.tvars τ₂ (Ty.tvars τ₁ acc)
  | .list τ, acc | .ref τ, acc => Ty.tvars τ acc

/-- 'a, 'b, …, 'z, 'a26, 'a27, … -/
def tvarName (i : Nat) : String :=
  if i < 26 then "'" ++ (Char.ofNat ('a'.toNat + i)).toString else s!"'a{i}"

partial def Ty.showWith (name : Nat → String) (τ : Ty) : String :=
  let arg (τ : Ty) : String :=
    match τ with
    | .arrow .. => "(" ++ Ty.showWith name τ ++ ")"
    | _ => Ty.showWith name τ
  match τ with
  | .int => "int"
  | .unit => "unit"
  | .tvar α => name α
  | .arrow τ₁ τ₂ => arg τ₁ ++ " -> " ++ Ty.showWith name τ₂
  | .list τ => arg τ ++ " list"
  | .ref τ => arg τ ++ " ref"

/-- A type in OCaml notation. -/
def Ty.show (τ : Ty) : String :=
  let vars := Ty.tvars τ []
  Ty.showWith (fun α => tvarName (vars.idxOf α)) τ

/-! ## Printing expressions -/

def opShow : IntOp → String
  | .add => "+" | .sub => "-" | .mul => "*"
  | .eq => "=" | .ne => "<>" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

/-- The precedences of an operator and of its operands, as in `Lot.Demo.Syntax`. -/
def opPrec : IntOp → Nat × Nat × Nat
  | .mul => (70, 70, 71)
  | .add | .sub => (65, 65, 66)
  | _ => (50, 51, 51)

def maxPrec : Nat := 1024

def paren (p q : Nat) (d : Doc) : Doc := if p > q then "(" ++ d ++ ")" else d

/-- The name of the variable bound at depth d. -/
def varName (d : Nat) : String :=
  (["x", "y", "z", "w", "u", "v"][d]?).getD s!"x{d}"

mutual
  /-- Whether the variable with index k occurs in e. -/
  partial def Expr.mentions (k : Nat) : Expr → Bool
    | .val v => Value.mentions k v
    | .var x => x == k
    | .app a b | .intOp _ a b | .index a b | .cons a b | .choice a b | .assign a b
    | .choiceSaved _ a b => Expr.mentions k a || Expr.mentions k b
    | .fix a | .ref a | .deref a => Expr.mentions k a
    | .split a f g | .splitSaved _ a f g =>
      Expr.mentions k a || Expr.mentions k f || Expr.mentions k g
    | .fail => false

  partial def Value.mentions (k : Nat) : Value → Bool
    | .lam b => Expr.mentions (k + 1) b
    | .tuple t => (Tuple.toList t).any (Value.mentions k)
    | _ => false
end

mutual
  /-- An expression in the demo syntax, at precedence p; ns names the variables in scope. -/
  partial def Expr.pp (ns : List String) (p : Nat) : Expr → Doc
    | .val v => Value.pp ns p v
    | .var x => ns.getD x s!"#{x}"
    | .app (.val (.lam b)) a =>
      let n := varName ns.length
      if Expr.mentions 0 b then
        paren p 10 ("let " ++ n ++ " = " ++ Expr.pp ns 0 a ++ " in " ++ Expr.pp (n :: ns) 0 b)
      else paren p 10 (Expr.pp ns 11 a ++ "; " ++ Expr.pp (n :: ns) 10 b)
    | .app f a => paren p 80 (Expr.pp ns 80 f ++ " " ++ Expr.pp ns 81 a)
    | .fix a => paren p 80 ("fix " ++ Expr.pp ns 81 a)
    | .intOp op a b =>
      let (q, l, r) := opPrec op
      paren p q (Expr.pp ns l a ++ " " ++ opShow op ++ " " ++ Expr.pp ns r b)
    | .index a b => paren p 90 (Expr.pp ns 90 a ++ ".(" ++ Expr.pp ns 0 b ++ ")")
    | .fail => "fail"
    | .choice a b => paren p 40 (Expr.pp ns 41 a ++ " | " ++ Expr.pp ns 40 b)
    | .split a f g =>
      paren p 80 ("split{" ++ Expr.pp ns 0 a ++ "} " ++ Expr.pp ns 81 f ++ " " ++ Expr.pp ns 81 g)
    | e@(.cons a b) =>
      match Expr.listElems e with
      | some es => "[" ++ Doc.cat (List.intersperse "; " (es.map (Expr.pp ns 11))) ++ "]"
      | none => paren p 60 (Expr.pp ns 61 a ++ " :: " ++ Expr.pp ns 60 b)
    | .ref a => paren p 80 ("ref " ++ Expr.pp ns 81 a)
    | .deref a => "!" ++ Expr.pp ns maxPrec a
    | .assign a b => paren p 30 (Expr.pp ns 31 a ++ " := " ++ Expr.pp ns 30 b)
    | .choiceSaved σ₀ a b =>
      paren p 40 (Expr.pp ns 41 a ++ " " ++ .mark ("|" ++ .sub (Store.pp σ₀)) ++ " " ++
        Expr.pp ns 40 b)
    | .splitSaved σ₀ a f g =>
      paren p 80 (.mark ("split" ++ .sub (Store.pp σ₀)) ++ "{" ++ Expr.pp ns 0 a ++ "} " ++
        Expr.pp ns 81 f ++ " " ++ Expr.pp ns 81 g)

  partial def Value.pp (ns : List String) (p : Nat) : Value → Doc
    | .unit => "()"
    | .int n => if n < 0 then paren p 0 (toString n) else toString n
    | .lam b => paren p 10 (Value.ppLam ns [] b)
    | .tuple t =>
      "[" ++ Doc.cat (List.intersperse "; " ((Tuple.toList t).map (Value.pp ns 11))) ++ "]"
    | .loc ℓ => s!"ℓ{ℓ}"

  /-- fun xs y₁ … yₙ -> body, where b is λy₁. … λyₙ. body and xs are already bound. -/
  partial def Value.ppLam (ns xs : List String) (b : Expr) : Doc :=
    let n := varName ns.length
    match b with
    | .val (.lam b') => Value.ppLam (n :: ns) (xs ++ [n]) b'
    | _ => "fun " ++ " ".intercalate (xs ++ [n]) ++ " -> " ++ Expr.pp (n :: ns) 0 b

  /-- The elements of e₁ :: … :: eₙ :: []. -/
  partial def Expr.listElems : Expr → Option (List Expr)
    | .val (.tuple .nil) => some []
    | .cons a b => (Expr.listElems b).map (a :: ·)
    | _ => none

  /-- A store, also used for the snapshot of a runtime node. -/
  partial def Store.pp (σ : Store) : Doc :=
    "{" ++ Doc.cat (List.intersperse ", "
      (σ.zipIdx.map fun (v, ℓ) => s!"ℓ{ℓ} ↦ " ++ Value.pp [] 0 v)) ++ "}"
end

/-! ## Stuck expressions -/

/-- The operation at which a stuck expression is stuck. -/
partial def stuckAt (e : Expr) : Expr :=
  let isVal : Expr → Bool | .val _ => true | _ => false
  let two (a b : Expr) := if !isVal a then stuckAt a else if !isVal b then stuckAt b else e
  let one (a : Expr) := if !isVal a then stuckAt a else e
  match e with
  | .app a b | .intOp _ a b | .index a b | .cons a b | .assign a b => two a b
  | .fix a | .ref a | .deref a => one a
  | .choice a _ | .split a _ _ | .choiceSaved _ a _ | .splitSaved _ a _ _ => stuckAt a
  | _ => e

def stuckShow (e : Expr) : String := (Expr.pp [] 0 (stuckAt e)).toText

/-! ## Rule names -/

/-- The rules of a step from e, from the outermost boundary rule to the rule at the redex.
It follows the cases of `Expr.outcome`. -/
partial def Expr.rules (e : Expr) : List String :=
  let operand (a : Expr) : List String :=
    match a with
    | .fail => ["ordinaryFail"]
    | .choice .. => ["ordinaryChoice"]
    | _ => Expr.rules a
  match e with
  | .app (.val (.lam _)) (.val _) => ["beta"]
  | .app (.val _) a => operand a
  | .app f _ => operand f
  | .fix (.val _) => ["fixUnfold"]
  | .fix a => operand a
  | .intOp _ (.val _) (.val _) => ["intOpEval"]
  | .intOp _ (.val _) b => operand b
  | .intOp _ a _ => operand a
  | .index (.val _) (.val _) => ["indexEval"]
  | .index (.val _) b => operand b
  | .index a _ => operand a
  | .cons (.val _) (.val _) => ["consTuple"]
  | .cons (.val _) b => operand b
  | .cons a _ => operand a
  | .ref (.val _) => ["alloc"]
  | .ref a => operand a
  | .deref (.val _) => ["deref"]
  | .deref a => operand a
  | .assign (.val _) (.val _) => ["assign"]
  | .assign (.val _) b => operand b
  | .assign a _ => operand a
  | .split .fail _ _ => ["splitFail"]
  | .split (.val _) _ _ => ["splitValue"]
  | .split (.choice (.val _) _) _ _ => ["splitChoice"]
  | .split a _ _ => "enterSplit" :: Expr.rules a
  | .splitSaved _ (.val _) _ _ => ["splitCommitValue"]
  | .splitSaved _ (.choice (.val _) _) _ _ => ["splitCommitChoice"]
  | .splitSaved _ .fail _ _ => ["splitRollback"]
  | .splitSaved _ a _ _ => "insideSplit" :: Expr.rules a
  | .choice .fail _ => ["choiceFail"]
  | .choice (.choice (.val _) _) _ => ["choiceExpose"]
  | .choice a _ => "enterChoice" :: Expr.rules a
  | .choiceSaved _ (.val _) _ => ["choiceCommitValue"]
  | .choiceSaved _ (.choice (.val _) _) _ => ["choiceCommitChoice"]
  | .choiceSaved _ .fail _ => ["choiceRollback"]
  | .choiceSaved _ a _ => "insideChoice" :: Expr.rules a
  | _ => []

/-! ## Running -/

inductive Result where
  | value (v : Value) (σ : Store)
  | choice (v : Value) (rest : Expr) (σ : Store)  -- v | rest
  | fail (σ : Store)
  | stuck (e : Expr) (σ : Store)
  | outOfSteps

/-- Takes up to k steps from ⟨e, σ⟩. -/
def run : Nat → Expr → Store → Result
  | 0, _, _ => .outOfSteps
  | k + 1, e, σ =>
    match e.step σ with
    | some (e', σ') => run k e' σ'
    | none =>
      match e with
      | .val v => .value v σ
      | .choice (.val v) rest => .choice v rest σ
      | .fail => .fail σ
      | _ => .stuck e σ

def maxSteps : Nat := 1000000

/-- The configurations from ⟨e, σ⟩, up to k steps. -/
def trace : Nat → Expr → Store → List Config
  | 0, e, σ => [(e, σ)]
  | k + 1, e, σ =>
    match e.step σ with
    | some (e', σ') => (e, σ) :: trace k e' σ'
    | none => [(e, σ)]

def maxTraceSteps : Nat := 200

/-! ## Reports -/

def cell (style : Json) (hs : Array Html) : Html :=
  .element "td" #[("style", style)] hs

def table (rows : Array (Array Html)) : Html :=
  .element "table" #[("style", json% {fontSize: "1.15em", borderSpacing: "1em 0.3em"})]
    (rows.map (.element "tr" #[]))

/-- The type of a program e and the head form it reaches from the empty store. -/
def report (src : String) (e : Expr) : Html × String :=
  let (tyH, tyT) := match infer e with
    | some τ => (span highlight #[.text (Ty.show τ)], Ty.show τ)
    | none => (span bad #[.text "rejected by type inference"], "rejected by type inference")
  let (resH, resT, σ?) := match run maxSteps e [] with
    | .value v σ => (span highlight #[.text (Value.show v)], Value.show v, some σ)
    | .choice v rest σ =>
      let restT := (Expr.pp [] 40 rest).toText
      (span .null #[span highlight #[.text (Value.show v)], .text s!" | {restT}"],
        s!"{Value.show v} | {restT}", some σ)
    | .fail σ => (span highlight #[.text "fail"], "fail", some σ)
    | .stuck e' σ =>
      (span bad #[.text s!"stuck at {stuckShow e'}"], s!"stuck at {stuckShow e'}", some σ)
    | .outOfSteps =>
      let s := s!"no head form after {maxSteps} steps"
      (span bad #[.text s], s, none)
  let storeT := (σ?.map Store.show).getD ""
  let storeRow := if σ?.isSome then #[#[cell muted #[.text "store"], cell .null #[.text storeT]]]
    else #[]
  let html := table <|
    #[#[cell muted #[.text "type"], cell .null #[tyH]],
      #[cell muted #[.text "result"], cell .null #[resH]]] ++ storeRow
  let text := s!"program: {src}\ntype:    {tyT}\nresult:  {resT}" ++
    (if σ?.isSome then s!"\nstore:   {storeT}" else "")
  (html, text)

/-- Every step from ⟨e, {}⟩ up to a head form, with the rules used. -/
def traceReport (src : String) (e : Expr) : Html × String :=
  let cs := trace maxTraceSteps e []
  let last := cs.getLastD (e, [])
  let ending : Option String :=
    match last.1.step last.2 with
    | some _ => some s!"no head form after {maxTraceSteps} steps"
    | none =>
      match last.1 with
      | .val _ | .fail | .choice (.val _) _ => none
      | e' => some s!"stuck at {stuckShow e'}"
  -- each row shows the rules of the step that reaches it
  let rules := [] :: cs.dropLast.map fun c => Expr.rules c.1
  let rows := (cs.zip rules).zipIdx.map fun (((e', σ), r), i) =>
    let changed := i > 0 && (Store.pp σ).toText != (Store.pp ((cs[i - 1]?.map (·.2)).getD σ)).toText
    let storeD : Doc := if changed then .mark (Store.pp σ) else Store.pp σ
    let arrow := if i == 0 then "" else "→"
    (#[cell muted #[.text arrow],
       cell .null #[(Expr.pp [] 0 e').toHtml],
       cell .null #[storeD.toHtml],
       cell (json% {color: "var(--vscode-descriptionForeground)", fontStyle: "italic"})
         #[.text (" › ".intercalate r)]],
     s!"{if i == 0 then " " else "→"} ⟨{(Expr.pp [] 0 e').toText}, {(Store.pp σ).toText}⟩" ++
       (if r.isEmpty then "" else s!"    {" › ".intercalate r}"))
  let endRows := ending.toList.map fun s => #[cell .null #[], cell .null #[span bad #[.text s]]]
  let html := table (rows.map Prod.fst ++ endRows).toArray
  let text := "\n".intercalate (s!"program: {src}" :: rows.map Prod.snd ++ ending.toList)
  (html, text)

def logHtml (h : Html × String) : Elab.Command.CommandElabM Unit := do
  logInfo (← Elab.Command.liftCoreM (MessageData.ofHtml h.1 h.2))

end Lot.Demo
