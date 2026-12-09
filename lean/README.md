# Arithmetic Polarization Conjecture: formal core

Lean 4 development accompanying the paper *Arithmetic Polarization Conjecture. Pure Motives, Intersection Pairings, the Explicit Formula, and the Generalized Riemann Hypothesis* (version 1.0.0).

Three files, 516 lines, 28 theorems, 18 definitions, no `sorry`.

| File | Content |
|---|---|
| `APCore.lean` | the Hermitian algebra of the corrected form; the radical; the criterion that a positive form forces the zeros onto the critical line (`weil_psd_iff_on_line`, `GRH_from_polarization`); the polar projection and its diagonal (`polarProj_orth`, `polarProj_diag`); the hyperbolic plane and the mixed signature; the finite place block (`Q8_local_factor`, `Q8_trace_i_sq`); the degree projectors in the finite model (`degree_projectors_d1`) |
| `APExamples.lean` | Lagrange interpolation in the commutator, Cayley--Hamilton for a two-by-two matrix, the rational inverse |
| `APStatements.lean` | the statement mirror of Section 12: `rad`, `AbcTarget`, `diagonalSquare`, `masonConstant`, `masonConstant_eq`, `polyRadical`, `MasonTarget`. Statements only; no conjecture is proved here |

## What this is and is not

The analytic inputs of the paper — meromorphic continuation of the completed $L$-function, the functional equation, the explicit formula, convergence of the zero sum — enter as hypotheses, exactly as they are cited in the text. What is formalised is the algebra that the paper uses on top of them: the Hermitian bookkeeping of the corrected form, the positivity criterion, the two-place signs, and the shape of the Section 12 statements.

No proof of the generalized Riemann hypothesis, of abc, or of the standard conjectures is contained in these files, and none is claimed.

## Build

```
lake exe cache get
lake build
```

Toolchain `leanprover/lean4:v4.36.0-rc2`, Mathlib at revision `b7fb16a940e9d6383e4376cecea18bb818a2d2e3`.

To check that nothing depends on `sorry`, run `./run_verify.sh`; it builds the development and fails if any declaration reports `declaration uses 'sorry'`.

Axioms: the theorems depend only on `propext`, `choice` and `Quot.sound`.
