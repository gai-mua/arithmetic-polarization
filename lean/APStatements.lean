/-
Arithmetic Polarization: statements of the targets of Section 12.

This file contains no proofs of the conjectures and no `sorry`.  It defines,
as Lean propositions, (i) the abc inequality in the shape stated in Section 12
of the paper, and (ii) the diagonal constant of the function-field test.  The
only theorem is an identity of integers, checked by the kernel.

The purpose is a specification: when a proof of the conjecture is available,
the target below is the proposition that the proof must establish, and the
statement can be compared line by line with the published shapes.
-/

import Mathlib

namespace ArithmeticPolarization.Statements

open scoped BigOperators

/-- The radical of a natural number: the product of its prime divisors. -/
def rad (n : ℕ) : ℕ := n.primeFactors.prod id

/-- The abc inequality over `ℚ` in the shape of Section 12: for coprime positive
`a`, `b` with `a + b = c`, and every `n`,
`c ≤ 2^(2^(2^(12n+90))) · rad(abc)^(1 + 1/(n+1))`.

The constant is the one of the announced statements of December 2026; this
definition asserts the shape, not the truth, of the inequality. -/
def AbcTarget : Prop :=
  ∀ (n a b c : ℕ), 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ((2 : ℝ) ^ ((12 * n : ℝ) + 90))) *
      ((rad (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)))

/-- For a curve of genus `g`, the self-intersection of the diagonal on `C × C`
is `2 - 2g`; the constant of Mason--Stothers is its negative. -/
def diagonalSquare (g : ℤ) : ℤ := 2 - 2 * g

/-- The Mason--Stothers constant `2g - 2`, read as minus the diagonal square. -/
def masonConstant (g : ℤ) : ℤ := -diagonalSquare g

/-- The two normalizations agree: the constant of the height inequality is
`2g - 2`.  This is the identity checked in the function-field test. -/
theorem masonConstant_eq (g : ℤ) : masonConstant g = 2 * g - 2 := by
  simp only [masonConstant, diagonalSquare]
  ring

/-- The radical of a polynomial over an algebraically closed field, in the sense
used by the function-field test: the product of `X - C r` over the distinct
roots of `p`. -/
noncomputable def polyRadical {k : Type} [Field k] [DecidableEq k]
    (p : Polynomial k) : Polynomial k :=
  p.roots.toFinset.prod fun r => Polynomial.X - Polynomial.C r

/-- Mason's theorem (Stothers--Mason) over `k[t]`, the genus-zero case of the
function-field test: for coprime nonzero `a`, `b` with `a + b = c`,
`max (deg a) (deg b) + 1 ≤ deg radical (a b c)`.

This is the statement of Theorem 12.6 specialized to the projective line; it is
recorded as a proposition, not proved. -/
def MasonTarget : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [DecidableEq k] (a b c : Polynomial k),
    a ≠ 0 → b ≠ 0 → a + b = c → IsCoprime a b →
      max a.natDegree b.natDegree + 1 ≤ (polyRadical (a * b * c)).natDegree

end ArithmeticPolarization.Statements

/-! ### Axiom audit -/

#print axioms ArithmeticPolarization.Statements.masonConstant_eq
