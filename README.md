# λot Calculus

The λot calculus extends the λ calculus with expressions that can produce zero,
one, or multiple results. Inspired by the Verse calculus, it lets these results
drive control flow directly, rather than simply collecting them into a list
(or a tuple, in Verse terminology). We focus on this aspect of Verse and leave
out logic programming. The name λot (pronounced “lot”) reflects the idea of
λ calculus with lots of results.

## Project Structure

**`Core/`** defines the syntax and small-step operational semantics of untyped
λot, with variables represented by De Bruijn indices.  We introduce `fail` and 
`choice` to express the zero or multiple results mentioned above, and `split` 
to let programs respond to them. If a computation produces no results, `split` 
calls a failure handler. Otherwise, it calls a success handler with the first 
value and a thunk that can be called to obtain the remaining results. Core also 
includes tuples for collecting results, as needed by `for` loops.

**`Library/`** derives `if` and `for` from `split`.

**`Examples/`** shows how λot programs behave, with comments in named notation
to help readers follow the De Bruijn terms.

**`Metatheory/`** proves three main properties:

  - **Determinism:** $e \to e_1 \land e \to e_2 \implies e_1 = e_2$.
  - **Preservation of closedness:** $\operatorname{closed}(e) \land e \to^{*} e' \implies \operatorname{closed}(e')$.
  - **Uniqueness of normal forms:** $e \to^{*} n_1 \land e \to^{*} n_2 \land (n_1 \nrightarrow) \land (n_2 \nrightarrow) \implies n_1 = n_2$.

To prove determinism, we define a single-step evaluator in **`Evaluation/`** and
prove in **`Metatheory/Evaluation/`** that it agrees with Core's reduction semantics.
The current language is untyped, so progress does not hold: an expression can get
stuck without producing a value.

These proofs and examples have helped us find errors in our original operational 
semantics. They increase our confidence that λot behaves as intended, though they 
cannot fully establish this on their own.

## How to Build

Install elan, which uses `lean-toolchain` to select Lean 4.35.0. Then run the
following commands from the repository root to download the dependency cache
and check the proofs. Dependency versions are recorded in `lake-manifest.json`.

```sh
lake exe cache get       # Download precompiled mathlib dependencies
lake build               # Check the definitions and metatheory proofs
lake build Lot.Examples  # Check the examples and their reduction proofs
```

## Remaining Work

The current language is untyped, so an expression can get stuck instead of
producing a result. Our next step is to define a simply typed λot calculus and
prove preservation and progress to rule out such cases for well-typed programs.
This initial type system will exclude the Z combinator, which is used to define
the derived for loop. We will then add references that can store functions, 
allowing recursion to be expressed within the typed language.

References also introduce the question of what happens to state when a
computation fails. Following Verse, we want writes from a failed computation
to be rolled back at the boundary that handles its failure. For `if`, writes
made by a failed condition must be undone before the `else` branch runs. For
`for`, a failed generator branch must leave the state unchanged, while updates
from successful iterations remain visible to later iterations. We will define
the stateful semantics of choice and `split`, then prove that the derived `if`
and `for` satisfy these properties.

The Verse calculus paper sketches this extension in Appendix F, leaving its
further development as future work. This gives us a starting point for studying
how failure, multiple results, and mutable state interact. By leaving out logic
programming, λot keeps that problem more manageable.
