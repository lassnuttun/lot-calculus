import Lot.Demo.Run

/-! An OCaml-like syntax for λot programs with named variables. -/

namespace Lot.Demo

open Lean

declare_syntax_cat lot
declare_syntax_cat lotClause

-- Atoms
syntax:max ident : lot
syntax:max num : lot
syntax "(" ")" : lot
syntax "fail" : lot
syntax "(" lot ")" : lot
syntax (name := lotList) "[" sepBy(lot:11, "; ") "]" : lot
syntax (name := lotFor) "for" "(" sepBy1(lotClause, "; ") ")" "do" lot "done" : lot
syntax:max "!" lot:max : lot

-- Operations, from the tightest to the loosest
syntax:90 lot:90 ".(" lot ")" : lot
syntax:80 lot:80 lot:81 : lot
syntax:80 "ref" lot:81 : lot
syntax:80 "split" "{" lot "}" lot:81 lot:81 : lot
syntax "one" "{" lot "}" : lot
syntax "all" "{" lot "}" : lot
syntax:70 lot:70 " * " lot:71 : lot
syntax:65 lot:65 " + " lot:66 : lot
syntax:65 lot:65 " - " lot:66 : lot
syntax:60 lot:61 " :: " lot:60 : lot
syntax:50 lot:51 " = " lot:51 : lot
syntax:50 lot:51 " <> " lot:51 : lot
syntax:50 lot:51 " < " lot:51 : lot
syntax:50 lot:51 " <= " lot:51 : lot
syntax:50 lot:51 " > " lot:51 : lot
syntax:50 lot:51 " >= " lot:51 : lot
syntax:40 lot:41 " | " lot:40 : lot
syntax:30 lot:31 " := " lot:30 : lot
syntax:20 (name := lotIf) "if" "(" sepBy1(lotClause, "; ") ")" "then" lot:20 "else" lot:20 : lot
syntax:10 lot:11 "; " lot:10 : lot
syntax:10 "let " ident ident* " = " lot " in " lot : lot
syntax:10 "let " "rec " ident ident* " = " lot " in " lot : lot
syntax:10 "fun " ident+ " -> " lot : lot

-- Clauses of if and for
syntax (name := lotBind) "let " ident " = " lot:11 : lotClause
syntax (name := lotCond) lot:11 : lotClause

/-- λx₁. … λxₙ. body -/
def lams (n : Nat) (body : Term) : MacroM Term :=
  n.foldM (fun _ _ b => `(Lot.Expr.lam $b)) body

def intOp (op : Name) (a b : Term) : MacroM Term :=
  `(Lot.Expr.intOp $(mkIdent op) $a $b)

/-- Translates a program into an `Expr`; env lists the variables in scope, innermost first. -/
partial def translate (env : List Name) (stx : TSyntax `lot) : MacroM Term := do
  let tr := translate env
  if stx.raw.getKind == ``lotList then
    let es ← stx.raw[1].getSepArgs.mapM (tr ⟨·⟩)
    return ← es.foldrM (fun e t => `(Lot.Expr.cons $e $t)) (← `(Lot.Expr.nil))
  if stx.raw.getKind == ``lotIf then
    let (cs, env') ← clauses env stx.raw[2].getSepArgs
    let e₁ ← translate env' ⟨stx.raw[5]⟩
    let e₂ ← tr ⟨stx.raw[7]⟩
    return ← `(Lot.ifThenElse [$cs,*] $e₁ $e₂)
  if stx.raw.getKind == ``lotFor then
    let (cs, env') ← clauses env stx.raw[2].getSepArgs
    let e ← translate env' ⟨stx.raw[5]⟩
    return ← `(Lot.forLoop [$cs,*] $e)
  match stx with
  | `(lot| $x:ident) =>
    match env.idxOf? x.getId with
    | some i => `(Lot.Expr.var $(quote i))
    | none => Macro.throwErrorAt x s!"unbound variable {x.getId}"
  | `(lot| $n:num) => `(Lot.Expr.int $n)
  | `(lot| ( )) => `(Lot.Expr.unit)
  | `(lot| fail) => `(Lot.Expr.fail)
  | `(lot| ( $e )) => tr e
  | `(lot| ! $e) => do `(Lot.Expr.deref $(← tr e))
  | `(lot| $a.($i)) => do `(Lot.Expr.index $(← tr a) $(← tr i))
  | `(lot| ref $e) => do `(Lot.Expr.ref $(← tr e))
  | `(lot| split { $e } $f $g) => do `(Lot.Expr.split $(← tr e) $(← tr f) $(← tr g))
  | `(lot| one { $e }) => do `(Lot.one $(← tr e))
  | `(lot| all { $e }) => do `(Lot.all $(← tr e))
  | `(lot| $f $a) => do `(Lot.Expr.app $(← tr f) $(← tr a))
  | `(lot| $a * $b) => do intOp ``IntOp.mul (← tr a) (← tr b)
  | `(lot| $a + $b) => do intOp ``IntOp.add (← tr a) (← tr b)
  | `(lot| $a - $b) => do intOp ``IntOp.sub (← tr a) (← tr b)
  | `(lot| $a :: $b) => do `(Lot.Expr.cons $(← tr a) $(← tr b))
  | `(lot| $a = $b) => do intOp ``IntOp.eq (← tr a) (← tr b)
  | `(lot| $a <> $b) => do intOp ``IntOp.ne (← tr a) (← tr b)
  | `(lot| $a < $b) => do intOp ``IntOp.lt (← tr a) (← tr b)
  | `(lot| $a <= $b) => do intOp ``IntOp.le (← tr a) (← tr b)
  | `(lot| $a > $b) => do intOp ``IntOp.gt (← tr a) (← tr b)
  | `(lot| $a >= $b) => do intOp ``IntOp.ge (← tr a) (← tr b)
  | `(lot| $a | $b) => do `(Lot.Expr.choice $(← tr a) $(← tr b))
  | `(lot| $a := $b) => do `(Lot.Expr.assign $(← tr a) $(← tr b))
  | `(lot| $a; $b) => do `(Lot.seq $(← tr a) $(← tr b))
  | `(lot| let $x $ys* = $e₁ in $e₂) => do
    let e₁ ← lams ys.size (← translate ((ys.map (·.getId)).toList.reverse ++ env) e₁)
    `(Lot.letIn $e₁ $(← translate (x.getId :: env) e₂))
  | `(lot| let rec $f $ys* = $e₁ in $e₂) => do
    let env' := (ys.map (·.getId)).toList.reverse ++ f.getId :: env
    let e₁ ← lams (ys.size + 1) (← translate env' e₁)
    `(Lot.letIn (Lot.Expr.fix $e₁) $(← translate (f.getId :: env) e₂))
  | `(lot| fun $xs* -> $e) => do
    lams xs.size (← translate ((xs.map (·.getId)).toList.reverse ++ env) e)
  | _ => Macro.throwErrorAt stx "unsupported syntax"
where
  /-- Translates clauses; returns them with the variables in scope after them. -/
  clauses (env : List Name) (cs : Array Syntax) : MacroM (Array Term × List Name) := do
    let mut env := env
    let mut out := #[]
    for c in cs do
      if c.getKind == ``lotBind then
        out := out.push (← `(Lot.Clause.bind $(← translate env ⟨c[3]⟩)))
        env := c[1].getId :: env
      else
        out := out.push (← `(Lot.Clause.expr $(← translate env ⟨c[0]⟩)))
    return (out, env)

/-- Prints the type of a program and the result of running it. -/
syntax (name := lotCmd) "#lot " lot : command

macro_rules
  | `(#lot $e) => do
    let src := (e.raw.getSubstring? (withTrailing := false)).map (·.toString) |>.getD ""
    `(#eval Lot.Demo.logHtml (Lot.Demo.report $(quote src) $(← translate [] e)))

/-- Prints every step of running a program, up to a head form. -/
syntax (name := lotTraceCmd) "#lot_trace " lot : command

macro_rules
  | `(#lot_trace $e) => do
    let src := (e.raw.getSubstring? (withTrailing := false)).map (·.toString) |>.getD ""
    `(#eval Lot.Demo.logHtml (Lot.Demo.traceReport $(quote src) $(← translate [] e)))

end Lot.Demo
