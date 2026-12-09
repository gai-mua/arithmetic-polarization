<p align="center">
  <a href="https://doi.org/10.5281/zenodo.24996501"><img src="assets/banner.png" alt="the arithmetic polarization at the centre; round it, clockwise from the top, local realization, the index inequality, the polar envelope, and the three consequences: the generalized Riemann hypothesis, the standard conjectures A, B, C, D and I, and, with the arithmetic Bogomolov–Miyaoka–Yau inequality, abc" width="100%"></a>
</p>

<p align="center">
  <a href="https://doi.org/10.5281/zenodo.24996501"><img src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.24996501-1E5A88?style=flat" alt="DOI 10.5281/zenodo.24996501"></a>
  <a href="https://hexagonmath.org/abs/2612.00920"><img src="https://img.shields.io/badge/Hexagon-2612.00920-1E5A88?style=flat" alt="Hexagon 2612.00920"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/paper-CC%20BY%204.0-0A131E?style=flat" alt="Paper: CC BY 4.0"></a>
  <a href="LICENSE-APACHE"><img src="https://img.shields.io/badge/Lean%20code-Apache%202.0-0A131E?style=flat" alt="Lean code: Apache 2.0"></a>
  <img src="https://img.shields.io/badge/Lean%204-28%20theorems%2C%2018%20definitions-536372?style=flat" alt="Lean 4: 28 theorems, 18 definitions">
  <img src="https://img.shields.io/badge/pages-70-536372?style=flat" alt="70 pages">
  <img src="https://img.shields.io/badge/version-1.0.0-536372?style=flat" alt="Version 1.0.0">
  <a href="https://orcid.org/0009-0000-8718-222X"><img src="https://img.shields.io/badge/ORCID-0009--0000--8718--222X-A6CE39?style=flat" alt="ORCID 0009-0000-8718-222X"></a>
</p>

<p align="center">
  <b><a href="paper/Arithmetic-Polarization-Conjecture.pdf">Read the paper</a></b> (0.6 MiB, 70 pages) ·
  <a href="https://doi.org/10.5281/zenodo.24996501">Zenodo</a> ·
  <a href="lean/">Lean companion</a> ·
  <a href="SHA256SUMS">Checksums</a>
</p>

# Arithmetic Polarization Conjecture

***Pure Motives, Intersection Pairings, the Explicit Formula, and the Generalized Riemann Hypothesis***

Vincent Liu · [WiseMotif.ai](https://wisemotif.ai) · Version 1.0.0 · December 2026 · doi:[10.5281/zenodo.24996501](https://doi.org/10.5281/zenodo.24996501) · hexagon:[2612.00920](https://hexagonmath.org/abs/2612.00920)

A research paper of the GAI-MUA programme of WiseMotif.ai.

## Abstract

One distribution admits two readings in the explicit formula: as traces of powers of local Frobenius together with the conductor, the archimedean places and the poles, and as a sum of a test transform over the zeros of a completed *L*-function. We propose that this distribution is an intersection number. The arithmetic polarization conjecture asks for correspondences, a degree correction and a Hermitian intersection form whose local intersections recover the explicit formula, whose corrected self-intersections are nonpositive, and whose construction is compatible with duality, induction and Tate twist. Weil's positivity criterion then gives the generalized Riemann hypothesis. The polar divisor is analysed in general: it contributes an envelope of hyperbolic planes, and its multiplicity is the dimension of the algebraic classes modulo homological equivalence, so that the bookkeeping of the conjecture presupposes the standard conjecture *D*. In the strong form a single adjoint acts on arithmetic tests and descends algebraically as the Lefschetz lowering operator; faithful comparison then yields the standard conjectures *A*, *B*, *C*, *D* and *I* on the specified varieties. Two tests are worked out unconditionally: the finite-place block for an interval of logarithmic length between log 2 and log 3 has signature (1,1), and the archimedean kernel changes sign; local positivity is therefore impossible and the index inequality is a global statement. Over a function field every clause is a theorem, and the conjecture passes that test: the envelope is one hyperbolic plane, positivity is Weil's theorem, and the constant of the height inequality is the self-intersection of the diagonal. The same analysis makes the frame concrete: together with the arithmetic Bogomolov–Miyaoka–Yau inequality, the conjecture yields a radical bound of the abc shape. What it proposes is therefore a frame rather than an isolated statement, in which positivity of the explicit formula, height inequalities and the standard conjectures for algebraic cycles appear as aspects of one intersection theory. A construction of the arithmetic polarization would be expected to disclose further correspondences of the same kind, between statements at present unrelated.

## Scope

The paper proposes a conjecture and does not prove it. Nothing here proves the Riemann hypothesis, any standard
conjecture, or the existence of the arithmetic polarization. The polar envelope theorem and the two obstruction
theorems are unconditional; the implication for the zeros, the comparison with the standard conjectures and the
identification of the correction with the standard conjecture D are conditional. The abc target of Section 12 is
conditional on the conjecture and on the arithmetic Bogomolov–Miyaoka–Yau inequality; no proof of abc is claimed.
The paper has not been refereed.

## The architecture of the paper

The paper is organised around one proposal: the distribution of the explicit formula is an intersection number.

**Three readings of one distribution (§1–2).** Weil's explicit formula identifies one distribution in two ways: place
by place, as traces of powers of local Frobenius together with the conductor, the archimedean factors and the pole
terms; in the complex plane, as a sum of a test transform over the zeros of the completed *L*-function. The paper
develops a third reading. Over a finite field the graph of a power of Frobenius meets the diagonal of *X* × *X* in the
fixed points, and the Hodge index theorem makes the same intersection form negative semidefinite on the orthogonal
complement of the fibre classes; counting points and reading the sign of a self-intersection are two aspects of one
product. The conjecture asks for the analogue over a number field.

**The arithmetic polarization conjecture (Conjecture 1.1).** Fix a number field *K* and a self-dual polarizable pure
motive *M* in the analytic class of §2. The conjecture asks for four layers: an object — a space of degree-corrected
arithmetic correspondence classes; a pairing — an ε-Hermitian form *J*, with ε the sign of the functional equation;
a local decomposition; and functoriality. The four conditions are:

1. *(i) Local realization*: Hermitian pairings *J*ᵥ indexed by the places, vanishing for all but finitely many,
   satisfy *J*(*Cf*, *Cg*) = Σᵥ *J*ᵥ(*Cf*, *Cg*); each local term depends only on the local datum and is invariant under
   unramified base change; and −*J*(*Cf*, *Cg*) = *B*(*f*, *g*), with *B* the pole-corrected Weil pairing.
2. *(ii) Index inequality*: ε*J*(*v*, *v*) ≤ 0 for every class *v*; after quotienting by the radical, −*J* is a positive
   inner product.
3. *(iii) Operations*: block-diagonal local traces add under direct sums of the same weight; duality induces the
   Hermitian adjoint; Tate twist is an isometry on centred classes.
4. *(iv) Passage between fields*: pullback and unnormalized trace pushforward are adjoint; the classes of an object
   over *F* are isometric to those of its induction to *K*; the identifications compose in towers.

Clause (i) carries the substance: an intersection number assembled from the places. Drop it, and the completion of
the test space for *B* satisfies the rest — a construction of positivity, not of geometry.

**From the index inequality to the critical line (§4).** By the identity of clause (i) and the sign of clause (ii),
*B*(*f*, *f*) = −*J*(*Cf*, *Cf*) is nonnegative; Weil's positivity criterion then places every zero in the critical
strip on Re *s* = (*w*+1)/2. This is Corollary 1.2, conditional on the conjecture.

**The polar envelope (§3).** Poles are the trivial contribution and must be removed before a sign can be asserted.
For a pure motive of weight *w* the only possible Tate summand is 𝟙(*w*/2), so the poles sit at *z* = ±½, with
multiplicity the dimension of the space of maps 𝟙(*w*/2) → *M*. Restricted to the polar evaluation functionals,
*B* is a direct sum indexed by the orbits of *z* ↦ −z̄: a pair {*z*₀, −z̄₀} with *z*₀ imaginary contributes a hyperbolic
plane, a fixed point on the imaginary axis a positive rank-one form. The correction is an orthogonal projection away
from a sum of hyperbolic planes; it is never negative semidefinite by itself, so the index inequality is a statement
about the quotient by the polar plane.

**The strong form and the standard conjectures (§6).** A strong form posits one adjoint operation with three
realizations: on test functions it induces the map `f ↦ f⋆`, on graded cohomology the Lefschetz lowering operator, and on
primitive cycles a faithful comparison. The comparison theorem then gives the standard conjectures *A*, *B*, *C*, *D*
and *I* on the varieties for which the strong form holds. Degree projectors appear as Lagrange interpolants in the
commutator *H* = *L*Λ − Λ*L*; the inverse of hard Lefschetz is a rational polynomial in the positive operator Λᵏ*L*ᵏ;
primitivity and the sign come from the comparison; numerical versus homological equivalence follows from the
Lefschetz decomposition together with *I*.

**The trivial correction is the standard conjecture D (§7).** For *M* = *h*²ʳ(*X*) the multiplicity of the polar
divisor equals the dimension of the codimension-*r* algebraic classes modulo homological equivalence; negative
definiteness lives on classes modulo numerical equivalence; agreement of the two dimensions is equivalent to *D* on
*X*. Here the conjecture exceeds the Riemann hypothesis in a precise manner.

**The two-place regime (§8).** Two unconditional tests show that the index inequality is global. For an interval of
logarithmic length between log 2 and log 3 only the place 2 contributes to *B*, and the finite-place block on a bump
and its translate is a hyperbolic plane — finite places alone are never positive semidefinite. The archimedean kernel
*K*(*t*) = Re ψ(¼ + *it*/2) − log π is negative at 0 and tends to +∞, changing sign near *t* = 6.290. Neither the finite
places nor the archimedean place carries the sign alone; a construction of *J* place by place must prove the
cancellation as a theorem about the sum.

**Functoriality (§9).** The conditions are tested against duality, quaternionic symmetry, ramified and archimedean
places, change of weight, and change of field; the local data of an elliptic curve at seven and of the quaternionic
extension are worked out.

**The function-field test and the shape of abc (§12).** Over a function field every clause is a theorem: the polar
envelope of the unit motive is one hyperbolic plane, positivity is Weil's theorem, the index inequality is the Hodge
index theorem, and the constant of the height inequality is −Δ², minus the self-intersection of the diagonal — exactly
the constant 2*g* − 2 of Mason–Stothers. The arithmetic case isolates the two halves: the index inequality, which is
the conjecture, and the arithmetic Bogomolov–Miyaoka–Yau inequality, which is open over the ring of integers. Together
they give the abc target of Conjecture 12.8, stated with the exponent 1 + 1/(*n*+1); no proof of abc is claimed.

## The Lean companion

[`lean/`](lean/) is the Lean 4 formal core of the paper: three modules with their root module, 516 lines, 28 theorems and 18 definitions,
with no `sorry`. It records the Hermitian bookkeeping of the corrected form, the positivity criterion that a positive
form forces the zeros onto the critical line, the polar projection and its diagonal, the hyperbolic plane and the
mixed signature, the finite-place block, the degree projectors, and the statement mirror of Section 12. The analytic
inputs — meromorphic continuation, the functional equation, the explicit formula, convergence of the zero sum — enter
as hypotheses, exactly as they are cited in the text. The theorems depend only on `propext`, `choice` and
`Quot.sound`; the toolchain is `leanprover/lean4:v4.36.0-rc2`, with Mathlib at revision
`b7fb16a940e9d6383e4376cecea18bb818a2d2e3`.

## Contents of the repository

| Path | Contents |
|---|---|
| [`paper/Arithmetic-Polarization-Conjecture.pdf`](paper/Arithmetic-Polarization-Conjecture.pdf) | the paper, as deposited at Zenodo |
| [`lean/`](lean/) | the Lean 4 formal core, unpacked from the deposited archive |
| [`ledger/final-v1.0.0.sha256`](ledger/final-v1.0.0.sha256) | the freeze lock: the 38 source and package files of version 1.0.0, paths relative to the paper's build directory |
| [`SHA256SUMS`](SHA256SUMS) | SHA-256 of the PDF and of the Lean archive deposited at Zenodo |
| [`assets/banner.png`](assets/banner.png) | the banner, 4800 × 1800 |
| [`assets/social-preview.png`](assets/social-preview.png) | the social preview, 1280 × 640 |
| [`CITATION.cff`](CITATION.cff) | the citation record |
| [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE) | the two licences, see [Licence](#licence) |

The LaTeX source is not kept here: it is public through the [Hexagon record](https://hexagonmath.org/abs/2612.00920).

## How to reproduce and verify

The paper: open [`paper/Arithmetic-Polarization-Conjecture.pdf`](paper/Arithmetic-Polarization-Conjecture.pdf); the PDF is the deposited file, byte for byte (SHA-256 in
[`SHA256SUMS`](SHA256SUMS)).

The Lean core:

```sh
cd lean
lake exe cache get
lake build
./run_verify.sh        # builds, then fails if any declaration uses 'sorry'
```

The toolchain `leanprover/lean4:v4.36.0-rc2` is pinned by `lean/lean-toolchain`, Mathlib by `lean/lakefile.toml`;
`lake exe cache get` downloads the Mathlib build for that revision, so a first build needs no compilation of Mathlib.
`run_verify.sh` builds the development and fails on any `sorry`.

The LaTeX source: obtain it from the Hexagon record; it compiles with pdfLaTeX alone (`pdflatex main.tex` three
times), with no script and no bibliography program.

The freeze: `ledger/final-v1.0.0.sha256` lists the 38 source and package files of version 1.0.0. The PDF in `paper/`
is the frozen file, byte for byte; its SHA-256 is in [`SHA256SUMS`](SHA256SUMS).

## Scope and boundaries

The paper is a framework, not a proof of its consequences. It does not prove the generalized Riemann hypothesis, the
standard conjectures, or abc, and it does not construct the arithmetic polarization; the remaining construction
problem is the subject of Section 11. The polar envelope theorem and the two obstruction theorems of Section 8 are
unconditional; Corollary 1.2, the comparison theorem of Section 6 and the identification of Section 7 are conditional
on the conjecture. The abc target of Section 12 is conditional on the conjecture and on the arithmetic
Bogomolov–Miyaoka–Yau inequality, and it is qualitative: no constant is asserted. Two announcements of December 2026,
with formal statements released, are cited as independent; nothing in the paper depends on them.

## Authorship and the use of AI

WiseMotif.ai is an AI-native company, and the research reported here was carried out throughout with AI assistance,
including the GAI-MUA engine for reasoning and the discovery of mathematical structure, for search and for formal
verification. The ideas, the framework and the theory of the arithmetic polarization originate with the author, who
is responsible for the paper. The work is protected by copyright.

## Citation

```bibtex
@misc{Liu2026ArithmeticPolarization,
  author    = {Liu, Vincent},
  title     = {Arithmetic Polarization Conjecture. Pure Motives, Intersection Pairings, the Explicit Formula, and the Generalized Riemann Hypothesis},
  year      = {2026},
  version   = {1.0.0},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.24996501},
  url       = {https://doi.org/10.5281/zenodo.24996501}
}
```

## Licence

The text of the paper is released under the Creative Commons Attribution 4.0 International licence
([`LICENSE`](LICENSE)); the Lean code of the formal core under the Apache License 2.0
([`LICENSE-APACHE`](LICENSE-APACHE)). See [`NOTICE`](NOTICE). The licences are those printed on the paper's
copyright page.

---

<sub>Vincent Liu · <a href="https://wisemotif.ai">WiseMotif.ai</a> · ORCID <a href="https://orcid.org/0009-0000-8718-222X">0009-0000-8718-222X</a> · <a href="https://grothendiecklab.com">Grothendieck Lab</a></sub>
