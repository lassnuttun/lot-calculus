# λot Calculus

A Lean 4 formalization of λot, a λ calculus with expressions that produce zero,
one, or multiple results, and with mutable references whose writes are rolled
back on failure. See the progress report for the design and the results.

## Building

Install elan, which uses `lean-toolchain` to select Lean 4.35.0. From the
repository root, run:

```sh
lake exe cache get       # Download precompiled mathlib dependencies
lake build               # Check the proofs, the examples and the axioms used
lake build Lot.Demo      # Run the demo programs and print their output
ocaml Lot/Demo.ml        # Run the OCaml version of the demo, for comparison
```

`lake build` succeeds only if Lean verifies every proof of the metatheory, every
example program in `Lot/Examples/` reduces to the result or has the type stated
with it, and every declaration depends on no axioms other than the standard ones
of Lean: `propext`, `Classical.choice` and `Quot.sound`.

## Code Organization

```
Lot/
├── Core/                     Core definitions of λot
│   ├── Syntax.lean
│   └── Reduction.lean        Small-step semantics
├── Evaluation/               Evaluator
├── Library/                  Syntactic sugar: if and for
├── Typing/                   Type system
│   ├── Types.lean            Types and type substitutions
│   └── Rules.lean            Typing rules
├── Inference/                Type inference
│   ├── Constraints.lean      Constraint generation
│   ├── Unification.lean
│   └── Infer.lean
├── Metatheory/               Theorems about λot and their proofs
│   ├── Evaluation/           The evaluator computes exactly the reduction steps
│   ├── Determinism.lean      Reduction is deterministic
│   ├── TypeSoundness.lean
│   ├── Boundary.lean         Transactionality of split and |
│   └── Inference/            Type inference finds principal types for the typing rules
├── Examples/                 Checked examples that introduce the language
│   ├── Results.lean          Expressions with zero, one or many results
│   ├── Control.lean          Control flow driven by results
│   ├── Recursion.lean
│   ├── Store.lean            Mutable references
│   └── Typing.lean           Well-typed and ill-typed programs
├── Demo/
│   ├── Syntax.lean           OCaml-like notation for core terms
│   └── Run.lean              Displays type, result and steps in the editor or terminal
├── Demo.lean                 Demo programs
├── Demo.ml                   The demo in OCaml, for comparison
└── AxiomCheck.lean           Check of the axioms used
```

The tree lists only the main files. The other files hold auxiliary
definitions and lemmas.

## The Demo

`Lot/Demo.lean` is written in an OCaml-like syntax, with named variables and
syntactic sugar such as `let`, `if` and `for`. Two commands pass a program to
the type checker and the evaluator:

- `#lot e` prints the inferred type of `e`, or that inference rejects `e`. It
  then evaluates `e` from the empty store and prints where evaluation stops:
  `fail`, a value `v`, or `v | rest` when more results may follow. Last, it
  prints the final store.
- `#lot_trace e` prints each step of evaluating `e`, with the reduction rule
  used.

In a terminal the output is plain text. In VS Code with the Lean 4 extension,
the infoview formats it for reading: tables, snapshots as subscripts, and
highlighted runtime nodes and changes to the store.

`Lot/Demo.ml` writes the same program in OCaml, for comparison. Running it is
optional and needs an OCaml installation, for example `sudo apt install ocaml`
on Debian or Ubuntu. It was tested with OCaml 5.4.0.
