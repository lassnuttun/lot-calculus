# λot Calculus

A Lean 4 formalization of λot, a λ calculus with expressions that produce zero,
one, or multiple results, and with mutable references whose writes are rolled
back on failure. See the progress report for the design and the results.

## Building

Install elan, which uses `lean-toolchain` to select Lean 4.35.0. Dependency
versions are recorded in `lake-manifest.json`. From the repository root, run:

```sh
lake exe cache get       # Download precompiled mathlib dependencies
lake build               # Check the definitions and metatheory proofs
lake build Lot.Examples  # Check the examples
```

The proofs are checked if both builds succeed. The code contains no `sorry`.

## Where to Look

| File | Contents |
| --- | --- |
| `Lot/Core/Syntax.lean` | Syntax |
| `Lot/Core/Reduction.lean` | Small-step reduction rules |
| `Lot/Library/Derived.lean` | `if` and `for`, derived from `split` |
| `Lot/Typing/Rules.lean` | Typing rules |
| `Lot/Inference/Infer.lean` | Type inference |
| `Lot/Metatheory/Determinism.lean` | Determinism |
| `Lot/Metatheory/ScopePreservation.lean` | Preservation of closedness |
| `Lot/Metatheory/NormalForms.lean` | Uniqueness of normal forms |
| `Lot/Metatheory/Progress.lean` | Progress of the type system |
| `Lot/Metatheory/Preservation.lean` | Preservation of the type system |
| `Lot/Metatheory/TypeSoundness.lean` | Soundness of the type system |
| `Lot/Metatheory/Inference/` | Soundness and completeness of type inference |
| `Lot/Metatheory/Boundary.lean` | Rollback and commit at `split` and `\|` |
| `Lot/Examples/` | Example programs, checked to reduce to their stated results or to have their stated types |
