/-
Arithmetic Polarization: the two mechanisms of the strong form.

Section 6 of the paper deduces the standard conjectures from two elementary
algebraic facts: the degree projectors are Lagrange interpolants in the operator
`H`, and the Lefschetz inverse descends to rational coefficients by an inverse
obtained from the characteristic polynomial.  Both are proved here in the
smallest case in which they are not formal, over the rationals and in ranks
three and two.  No analytic input enters.

Main results.
* `lagrange_three` : the quadratic interpolant takes the prescribed values at
  three distinct nodes.
* `cayley_hamilton_two` : a two-by-two matrix satisfies its characteristic
  polynomial, written as `A * (tr A - A) = det A`.
* `rational_inverse_two` : consequently the inverse is a rational expression in
  `A` and `1 / det A`, with denominator `det A`.
-/

import Mathlib

namespace ArithmeticPolarization.Examples

/-! ### 1. Lagrange interpolation at three nodes -/

/-- The quadratic interpolant through `(aᵢ, yᵢ)`, written as a sum of the three
Lagrange basis polynomials. -/
noncomputable def lag (a0 a1 a2 y0 y1 y2 x : ℚ) : ℚ :=
  y0 * ((x - a1) * (x - a2) / ((a0 - a1) * (a0 - a2))) +
    y1 * ((x - a0) * (x - a2) / ((a1 - a0) * (a1 - a2))) +
    y2 * ((x - a0) * (x - a1) / ((a2 - a0) * (a2 - a1)))

/-- At each node the interpolant returns the prescribed value.  This is the
algebra behind the degree projectors `p_i(H)` of the paper. -/
theorem lagrange_three {a0 a1 a2 y0 y1 y2 : ℚ}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    lag a0 a1 a2 y0 y1 y2 a0 = y0 ∧
      lag a0 a1 a2 y0 y1 y2 a1 = y1 ∧
        lag a0 a1 a2 y0 y1 y2 a2 = y2 := by
  have h10 : a1 - a0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h01)
  have h20 : a2 - a0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h02)
  have h21 : a2 - a1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  have h01' : a0 - a1 ≠ 0 := sub_ne_zero.mpr h01
  have h02' : a0 - a2 ≠ 0 := sub_ne_zero.mpr h02
  have h12' : a1 - a2 ≠ 0 := sub_ne_zero.mpr h12
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [lag] <;>
    field_simp <;>
    ring

/-! ### 2. The rational inverse in rank two -/

/-- Cayley--Hamilton in rank two, in the form used for the descent of the
Lefschetz inverse: `A * (tr A · 1 − A) = det A · 1`. -/
theorem cayley_hamilton_two (A : Matrix (Fin 2) (Fin 2) ℚ) :
    A * (A.trace • (1 : Matrix (Fin 2) (Fin 2) ℚ) - A) = A.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] <;>
    ring

/-- The inverse of a two-by-two matrix with nonzero determinant is a rational
expression in the matrix and the reciprocal of the determinant. -/
theorem rational_inverse_two (A : Matrix (Fin 2) (Fin 2) ℚ) (h : A.det ≠ 0) :
    A * (A.det⁻¹ • (A.trace • (1 : Matrix (Fin 2) (Fin 2) ℚ) - A)) = 1 := by
  rw [Matrix.mul_smul, cayley_hamilton_two, smul_smul, inv_mul_cancel₀ h, one_smul]

end ArithmeticPolarization.Examples

/-! ### 3. Axiom audit -/

#print axioms ArithmeticPolarization.Examples.lagrange_three
#print axioms ArithmeticPolarization.Examples.cayley_hamilton_two
#print axioms ArithmeticPolarization.Examples.rational_inverse_two
