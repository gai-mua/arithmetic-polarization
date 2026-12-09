/-
Arithmetic Polarization: formal core.

The logical skeleton of the arithmetic polarization conjecture, the algebra of its
polar correction, and the numerical witnesses of the two-place regime.  Everything
is algebra; the analytic inputs of the paper (meromorphic continuation, the
functional equation, the explicit formula, convergence of the zero sum) enter as
hypotheses, exactly as they are cited.

Main results.
* `weil_psd_iff_on_line` : in the finite multiplicity model, Weil positivity for all
  tests is equivalent to the reality of every ordinate.
* `GRH_from_polarization` : a class map into a negative semidefinite Hermitian space,
  with `B(f,f) = -J(C f, C f)`, forces every zero onto the critical line.
* `polarProj_orth`, `polarProj_diag` : the polar projection is orthogonal and changes
  the quadratic form by exactly the hyperbolic cross term.
* `hyperbolic_indefinite` : a hyperbolic plane is indefinite; local positivity is
  impossible, so the index inequality is genuinely global.
* `mixed_signature` : the two-place block has eigenvalues of opposite sign.
* `Q8_local_factor`, `Q8_trace_i`, `Q8_trace_i_sq` : the quaternionic local data.
* `degree_projectors_d1` : the Lagrange degree projectors are orthogonal idempotents.
-/

import Mathlib

noncomputable section

open Classical

namespace ArithmeticPolarization

/-! ### 1. Hermitian forms over `ℂ` -/

/-- A Hermitian form on a complex vector space, linear in the first variable. -/
structure HermForm (V : Type*) [AddCommGroup V] [Module ℂ V] where
  form : V → V → ℂ
  add_left : ∀ x y z : V, form (x + y) z = form x z + form y z
  smul_left : ∀ (c : ℂ) (x y : V), form (c • x) y = c * form x y
  conj_symm : ∀ x y : V, form y x = star (form x y)

namespace HermForm

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (F : HermForm V)

@[simp] theorem zero_left (y : V) : F.form 0 y = 0 := by
  have h := F.smul_left (0 : ℂ) (0 : V) y
  simpa using h

theorem zero_right (x : V) : F.form x 0 = 0 := by
  have h := F.conj_symm 0 x
  rw [F.zero_left, star_zero] at h
  exact h

theorem add_right (x y z : V) : F.form x (y + z) = F.form x y + F.form x z := by
  have h := F.conj_symm (y + z) x
  rw [F.add_left] at h
  rw [h, star_add, F.conj_symm x y, F.conj_symm x z]
  simp

theorem smul_right (c : ℂ) (x y : V) : F.form x (c • y) = star c * F.form x y := by
  have h := F.conj_symm (c • y) x
  rw [F.smul_left] at h
  rw [h, star_mul, F.conj_symm x y, star_star]
  ring

theorem neg_left (x y : V) : F.form (-x) y = - F.form x y := by
  rw [show -x = (-1 : ℂ) • x from (neg_one_smul ℂ x).symm, F.smul_left]
  simp

theorem neg_right (x y : V) : F.form x (-y) = - F.form x y := by
  rw [show -y = (-1 : ℂ) • y from (neg_one_smul ℂ y).symm, F.smul_right]
  simp

theorem sub_left (x y z : V) : F.form (x - y) z = F.form x z - F.form y z := by
  rw [sub_eq_add_neg, F.add_left, F.neg_left]
  ring

theorem sub_right (x y z : V) : F.form x (y - z) = F.form x y - F.form x z := by
  rw [sub_eq_add_neg, F.add_right, F.neg_right]
  ring

theorem diag_star (x : V) : star (F.form x x) = F.form x x :=
  (F.conj_symm x x).symm

/-- Negative semidefiniteness. -/
def IsNSD : Prop := ∀ v : V, (F.form v v).re ≤ 0

/-- Positive semidefiniteness. -/
def IsPSD : Prop := ∀ v : V, 0 ≤ (F.form v v).re

end HermForm

/-! ### 2. The finite Weil model -/

variable (Z : Finset ℂ)

/-- The Weil form of the finite zero model in centred coordinates. -/
def weilF (f g : ℂ → ℂ) : ℂ := ∑ z ∈ Z, f z * star (g (- star z))

/-- Reflection invariance of the zero multiset: the centred functional equation. -/
def ReflInv (Z : Finset ℂ) : Prop := ∀ z ∈ Z, - star z ∈ Z

variable {Z}

theorem weilF_add_left (f₁ f₂ g : ℂ → ℂ) :
    weilF Z (f₁ + f₂) g = weilF Z f₁ g + weilF Z f₂ g := by
  unfold weilF
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by simp [add_mul]

theorem weilF_smul_left (c : ℂ) (f g : ℂ → ℂ) :
    weilF Z (c • f) g = c * weilF Z f g := by
  unfold weilF
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by simp [mul_assoc]

/-- Reflection of the zero multiset preserves sums. -/
theorem sum_reflect (hZ : ReflInv Z) (H : ℂ → ℂ) :
    ∑ z ∈ Z, H (- star z) = ∑ z ∈ Z, H z := by
  have himg : Z.image (fun z => - star z) = Z := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro w hw
      simp only [Finset.mem_image] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      exact hZ z hz
    · intro w hw
      exact Finset.mem_image.mpr ⟨- star w, hZ w hw, by simp⟩
  have hinj : ∀ a ∈ Z, ∀ b ∈ Z, - star a = - star b → a = b := by
    intro a _ b _ hab
    exact star_injective (neg_injective hab)
  rw [(Finset.sum_image hinj).symm, himg]

/-- The Weil form is Hermitian: reflection invariance of the zeros is the content. -/
theorem weilF_conj_symm (hZ : ReflInv Z) (f g : ℂ → ℂ) :
    weilF Z g f = star (weilF Z f g) := by
  unfold weilF
  rw [star_sum]
  simp only [star_mul, star_star]
  have h := sum_reflect hZ (fun z => g z * star (f (- star z)))
  have h' : ∑ z ∈ Z, g (- star z) * star (f z)
      = ∑ z ∈ Z, g z * star (f (- star z)) := by
    simpa using h
  rw [← h']

/-- The Weil form as a Hermitian form. -/
def weilHerm (hZ : ReflInv Z) : HermForm (ℂ → ℂ) where
  form := weilF Z
  add_left := fun x y z => weilF_add_left x y z
  smul_left := fun c x y => weilF_smul_left c x y
  conj_symm := fun x y => weilF_conj_symm hZ x y

/-! ### 3. Weil positivity is equivalent to the critical line -/

theorem weilF_on_line_nonneg (h : ∀ z ∈ Z, z.re = 0) (f : ℂ → ℂ) :
    0 ≤ (weilF Z f f).re := by
  unfold weilF
  have hterm : ∀ z ∈ Z, f z * star (f (- star z)) = f z * star (f z) := by
    intro z hz
    have hstar : star z = - z := by
      apply Complex.ext
      · simp [Complex.star_def, h z hz]
      · simp [Complex.star_def]
    have hz' : - star z = z := by rw [hstar]; ring
    rw [hz']
  rw [Finset.sum_congr rfl hterm, Complex.re_sum]
  refine Finset.sum_nonneg fun z _ => ?_
  have : (f z * star (f z)).re = Complex.normSq (f z) := by
    simp [Complex.mul_conj, Complex.normSq]
  rw [this]
  exact Complex.normSq_nonneg _

/-- **Weil positivity criterion, finite model.** The Weil form is positive
semidefinite exactly when every zero lies on the critical line. -/
theorem weil_psd_iff_on_line (hZ : ReflInv Z) :
    (∀ f : ℂ → ℂ, 0 ≤ (weilF Z f f).re) ↔ (∀ z ∈ Z, z.re = 0) := by
  constructor
  · intro hpsd
    by_contra hcon
    push_neg at hcon
    obtain ⟨z₀, hz₀, hre₀⟩ := hcon
    have hz₁ : - star z₀ ∈ Z := hZ z₀ hz₀
    have hne : - star z₀ ≠ z₀ := by
      intro h
      have h' : star z₀ = - z₀ := by
        simpa using congrArg Neg.neg h
      have hre : z₀.re = 0 := by
        have := congrArg Complex.re h'
        simp [Complex.star_def] at this
        linarith
      exact hre₀ hre
    set f : ℂ → ℂ := fun w => if w = z₀ then 1 else if w = - star z₀ then -1 else 0
      with hf
    have hfeval : ∀ w : ℂ, f w = if w = z₀ then (1 : ℂ) else if w = - star z₀ then -1 else 0 :=
      fun w => by rw [hf]
    have houtside : ∀ z ∈ Z, z ∉ ({z₀, - star z₀} : Finset ℂ) →
        f z * star (f (- star z)) = 0 := by
      intro z _ hz
      have h1 : z ≠ z₀ := fun h => hz (by simp [h])
      have h2 : z ≠ - star z₀ := fun h => hz (by simp [h])
      have h4 : - star z ≠ z₀ := by
        intro hh
        apply h2
        have hstar : star z = - z₀ := by
          have := congrArg Neg.neg hh
          simpa using this
        calc z = star (star z) := (star_star z).symm
          _ = star (- z₀) := by rw [hstar]
          _ = - star z₀ := by simp
      have h5 : - star z ≠ - star z₀ :=
        fun h => h1 (star_injective (by simpa using congrArg Neg.neg h))
      have hfz : f z = 0 := by
        rw [hfeval z, if_neg h1, if_neg h2]
      have hfz' : f (- star z) = 0 := by
        rw [hfeval (- star z), if_neg h4, if_neg h5]
      rw [hfz, hfz']; simp
    have hsub : ({z₀, - star z₀} : Finset ℂ) ⊆ Z := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h
      · simpa [h] using hz₀
      · simpa [h] using hz₁
    have hne' : z₀ ≠ - star z₀ := fun h => hne h.symm
    have hval : weilF Z f f = -2 := by
      unfold weilF
      rw [← Finset.sum_subset hsub houtside]
      rw [Finset.sum_insert (by simpa using hne'), Finset.sum_singleton]
      rw [hfeval z₀, hfeval (- star z₀), hfeval (- star (- star z₀))]
      rw [if_neg hne', if_neg hne]
      norm_num
    have := hpsd f
    rw [hval] at this
    norm_num at this
  · intro hline f
    exact weilF_on_line_nonneg hline f

/-! ### 4. Arithmetic polarization implies the generalized Riemann hypothesis -/

/-- **Main implication.** If the arithmetic polarization supplies a class map into a
space with a negative semidefinite Hermitian form, and the polarization identity
`B(f,f) = -J(C f, C f)` holds for every test, then every zero lies on the line. -/
theorem GRH_from_polarization {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hZ : ReflInv Z) (J : HermForm V) (C : (ℂ → ℂ) → V)
    (hnsd : J.IsNSD)
    (hident : ∀ f : ℂ → ℂ, weilF Z f f = - J.form (C f) (C f)) :
    ∀ z ∈ Z, z.re = 0 := by
  rw [← weil_psd_iff_on_line hZ]
  intro f
  rw [hident f, Complex.neg_re, neg_nonneg]
  exact hnsd (C f)

/-! ### 5. The polar plane -/

variable {W : Type*} [AddCommGroup W] [Module ℂ W] (J : HermForm W)

/-- Orthogonal projection away from a pair of isotropic vectors. -/
def polarProj (eP eM : W) (x : W) : W :=
  x - J.form x eM • eP - J.form x eP • eM

/-- The projection annihilates both polar directions. -/
theorem polarProj_orth (eP eM : W)
    (hpp : J.form eP eP = 0) (hmm : J.form eM eM = 0) (hpm : J.form eP eM = 1) (x : W) :
    J.form (polarProj J eP eM x) eP = 0 ∧
    J.form (polarProj J eP eM x) eM = 0 := by
  have hpe : J.form eM eP = 1 := by
    rw [J.conj_symm eP eM, hpm]; simp
  constructor
  · simp only [polarProj, J.sub_left, J.sub_right, J.smul_left, J.smul_right, hpp, hmm, hpe, hpm]
    ring
  · simp only [polarProj, J.sub_left, J.sub_right, J.smul_left, J.smul_right, hpp, hmm, hpe, hpm]
    ring

/-- **The polar correction.** Projecting away from a hyperbolic pair subtracts
exactly the real part of the hyperbolic cross term. -/
theorem polarProj_diag (eP eM : W)
    (hpp : J.form eP eP = 0) (hmm : J.form eM eM = 0) (hpm : J.form eP eM = 1) (x : W) :
    J.form (polarProj J eP eM x) (polarProj J eP eM x)
      = J.form x x
        - (J.form x eP * star (J.form x eM) + star (J.form x eP * star (J.form x eM))) := by
  have hpe : J.form eM eP = 1 := by
    rw [J.conj_symm eP eM, hpm]; simp
  simp only [polarProj, J.sub_left, J.sub_right, J.add_left, J.add_right,
    J.smul_left, J.smul_right, hpp, hmm, hpe, hpm, HermForm.zero_left, HermForm.zero_right,
    J.conj_symm x eP, J.conj_symm x eM, star_star, star_mul]
  ring

/-- A hyperbolic plane is indefinite: no local positivity is available. -/
theorem hyperbolic_indefinite (eP eM : W)
    (hpp : J.form eP eP = 0) (hmm : J.form eM eM = 0) (hpm : J.form eP eM = 1) :
    (0 < (J.form (eP + eM) (eP + eM)).re) ∧
    ((J.form (eP - eM) (eP - eM)).re < 0) := by
  have hpe : J.form eM eP = 1 := by
    rw [J.conj_symm eP eM, hpm]; simp
  constructor
  · simp only [J.add_left, J.add_right, hpp, hmm, hpe, hpm, HermForm.zero_left,
      HermForm.zero_right]
    norm_num
  · simp only [J.sub_left, J.sub_right, hpp, hmm, hpe, hpm, HermForm.zero_left,
      HermForm.zero_right]
    norm_num

/-! ### 6. The two-place matrix -/

/-- The real symmetric form of the finite-place block on the mixed span. -/
def mixedForm (c : ℝ) (x y : ℝ × ℝ) : ℝ :=
  - (c * (x.1 * y.2 + x.2 * y.1))

/-- The mixed block has a positive and a negative direction. -/
theorem mixed_signature (c : ℝ) (hc : 0 < c) :
    mixedForm c (1, 1) (1, 1) = - 2 * c ∧ mixedForm c (1, -1) (1, -1) = 2 * c := by
  constructor <;> simp [mixedForm] <;> ring

/-! ### 7. The quaternionic local data -/

/-- In the quaternionic example the two local computations give the same factor. -/
theorem Q8_local_factor (T : ℂ) :
    (1 - Complex.I * T) * (1 + Complex.I * T) = 1 + T ^ 2 := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (- (T ^ 2)) * hI

/-- The faithful two-dimensional representation of the quaternionic group. -/
def q8i : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
def q8j : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

theorem Q8_trace_i : Matrix.trace q8i = 0 := by
  simp [q8i, Matrix.trace, Fin.sum_univ_two]

theorem Q8_trace_i_sq : Matrix.trace (q8i * q8i) = -2 := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp [q8i, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, hI]
  norm_num

theorem Q8_anticommute : q8i * q8j = - (q8j * q8i) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [q8i, q8j, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two]



/-! ### 8. Degree projectors, the model of dimension one -/

/-- The diagonal model of the degree operator for `d = 1`. -/
def Hdeg : Matrix (Fin 3) (Fin 3) ℚ := fun i j => if i = j then ((i.val : ℚ) - 1) else 0

/-- The Lagrange projectors `(H^2 + H)/2`, `(H^2 - H)/2` and `1 - H^2`. -/
def degP0 : Matrix (Fin 3) (Fin 3) ℚ := 1 - Hdeg * Hdeg
def degPP : Matrix (Fin 3) (Fin 3) ℚ := (1 / 2 : ℚ) • (Hdeg * Hdeg + Hdeg)
def degPM : Matrix (Fin 3) (Fin 3) ℚ := (1 / 2 : ℚ) • (Hdeg * Hdeg - Hdeg)

/-- The degree projectors are orthogonal idempotents summing to the identity:
the mechanism behind the derivation of the standard conjecture `C`. -/
theorem degree_projectors_d1 :
    degP0 * degP0 = degP0 ∧ degPP * degPP = degPP ∧ degPM * degPM = degPM ∧
    degP0 * degPP = 0 ∧ degP0 * degPM = 0 ∧ degPP * degPM = 0 ∧
    degP0 + degPP + degPM = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [degP0, degPP, degPM, Hdeg, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_three] <;> norm_num

end ArithmeticPolarization

/-! ### 9. Axiom audit -/

#print axioms ArithmeticPolarization.weil_psd_iff_on_line
#print axioms ArithmeticPolarization.GRH_from_polarization
#print axioms ArithmeticPolarization.polarProj_orth
#print axioms ArithmeticPolarization.polarProj_diag
#print axioms ArithmeticPolarization.hyperbolic_indefinite
#print axioms ArithmeticPolarization.mixed_signature
#print axioms ArithmeticPolarization.Q8_local_factor
#print axioms ArithmeticPolarization.Q8_trace_i_sq
#print axioms ArithmeticPolarization.degree_projectors_d1
