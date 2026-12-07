/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.GaussianSpace.InputMoments
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.AbsoluteExpectation

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Normal approximation for regular Rademacher sums

## Main definitions

The existing Boolean signs and uniform product measure are reused.

## Main results

The uniform Boolean product law realizes weighted independent Rademacher
coordinates. Their elementary moments reduce the general absolute-expectation
central limit estimate to the coefficient regularity bound.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §5.2, Theorem 5.16.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace BooleanAnalysis.ThresholdFunctions


/-- Twice the Gaussian density at zero is its first absolute moment's closed
form, `sqrt (2 / π)`. [OD14, Thm. 5.16] -/
lemma two_mul_standardGaussianPDF_zero :
    2 * standardGaussianPDF 0 = Real.sqrt (2 / Real.pi) := by
  rw [standardGaussianPDF_eq]
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), neg_zero, zero_div,
    Real.exp_zero, mul_one]
  rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs2 : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  field_simp
  nlinarith


private lemma abs_boolToSign_eq_one (b : Bool) : |boolToSign b| = 1 := by
  cases b <;> norm_num only [boolToSign_false, boolToSign_true, abs_one, abs_neg]
/-- A weighted Boolean coordinate is measurable. -/
lemma measurable_weighted_uniformBoolCoordinate {n : ℕ} (a : ℝ) (i : Fin n) :
    Measurable (fun x : BoolCube n ↦ a * boolToSign (x i)) :=
  ((measurable_of_finite boolToSign).comp (measurable_pi_apply i)).const_mul a
/-- A weighted Boolean coordinate belongs to every integrability class under the uniform product law. -/
lemma memLp_weighted_uniformBoolCoordinate {n : ℕ} (a : ℝ) (i : Fin n) (p : ℝ≥0∞) :
    MemLp (fun x : BoolCube n ↦ a * boolToSign (x i)) p
      (Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure) := by
  apply MemLp.of_bound (measurable_weighted_uniformBoolCoordinate a i).aestronglyMeasurable |a|
  exact Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_boolToSign_eq_one, mul_one]
/-- A weighted uniform Boolean coordinate has mean zero. [OD14, §5.2] -/
lemma integral_weighted_uniformBoolCoordinate {n : ℕ} (a : ℝ) (i : Fin n) :
    (∫ x : BoolCube n, a * boolToSign (x i)
      ∂(Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)) = 0 := by
  rw [integral_const_mul, GaussianSpace.hasInvarianceMoments_uniformBoolCoordinate i |>.mean,
    mul_zero]
/-- The second moment of a weighted Boolean coordinate is its squared coefficient. [OD14, §5.2] -/
lemma integral_sq_weighted_uniformBoolCoordinate {n : ℕ} (a : ℝ) (i : Fin n) :
    (∫ x : BoolCube n, (a * boolToSign (x i)) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)) = a ^ 2 := by
  simp only [mul_pow, boolToSign_sq, mul_one, integral_const,
    measureReal_univ_eq_one, one_smul]
/-- The third absolute moment of a weighted Boolean coordinate is the cube of its coefficient's absolute value. [OD14, §5.2] -/
lemma integral_abs_cube_weighted_uniformBoolCoordinate {n : ℕ} (a : ℝ) (i : Fin n) :
    (∫ x : BoolCube n, |a * boolToSign (x i)| ^ 3
      ∂(Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)) = |a| ^ 3 := by
  simp only [abs_mul, abs_boolToSign_eq_one, mul_one, integral_const,
    measureReal_univ_eq_one, one_smul]
/-- The third absolute power of a weighted Boolean coordinate is integrable. -/
lemma integrable_abs_cube_weighted_uniformBoolCoordinate {n : ℕ} (a : ℝ) (i : Fin n) :
    Integrable (fun x : BoolCube n ↦ |a * boolToSign (x i)| ^ 3)
      (Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure) := by
  simpa only [abs_mul, abs_boolToSign_eq_one, mul_one] using
    (integrable_const (μ := Measure.pi fun _ : Fin n ↦
      (PMF.uniformOfFintype Bool).toMeasure) (|a| ^ 3))
/-- Weighted Boolean coordinate signs are independent under the uniform product law. [OD14, §5.2] -/
lemma iIndepFun_weighted_uniformBoolCoordinate {n : ℕ} (a : Fin n → ℝ) :
    iIndepFun (fun i (x : BoolCube n) ↦ a i * boolToSign (x i))
      (Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure) :=
  iIndepFun_pi (μ := fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)
    (X := fun i b ↦ a i * boolToSign b) (fun _ ↦ (measurable_of_finite _).aemeasurable)
/-- The sum of cubed absolute coefficients is bounded by the largest absolute coefficient times their squared sum. [OD14, proof of Thm. 5.16]

**Proof sketch.** Bound each cubed absolute coefficient by the uniform coefficient bound times its square, then sum. -/
lemma sum_abs_cube_le_max_mul_sum_sq {n : ℕ} (a : Fin n → ℝ) {ε : ℝ}
    (hbound : ∀ i, |a i| ≤ ε) :
    ∑ i, |a i| ^ 3 ≤ ε * ∑ i, a i ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = |a i| * a i ^ 2 := by rw [← sq_abs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hbound i) (sq_nonneg _)

/-- A coefficient bound for a family with squared norm one is positive.
[OD14, §5.2] -/
lemma regularity_pos_of_sum_sq_eq_one {n : ℕ} (a : Fin n → ℝ) {ε : ℝ}
    (hnorm : ∑ i, a i ^ 2 = 1) (hregular : ∀ i, |a i| ≤ ε) : 0 < ε := by
  by_contra h
  have hz (i : Fin n) : a i = 0 :=
    abs_nonpos_iff.mp ((hregular i).trans (le_of_not_gt h))
  simp only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero] at hnorm
  norm_num at hnorm

/-- A normalized regular Rademacher sum has expected absolute value within a
universal constant times its largest coefficient of the Gaussian value.
[OD14, Thm. 5.16]

**Proof sketch.** Realize the signs as independent coordinates under the
uniform Boolean product law. Their second moments sum to one and their third
absolute moments sum to at most the coefficient bound. Apply the absolute-value
Stein estimate and identify product integration with cube expectation. -/
theorem rademacher_abs_expectation_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (a : Fin n → ℝ) {ε : ℝ},
      (∑ i : Fin n, a i ^ 2 = 1) → (∀ i, |a i| ≤ ε) →
      |expect (fun x ↦ |∑ i : Fin n, a i * boolToSign (x i)|) -
        Real.sqrt (2 / Real.pi)| ≤ C * ε := by
  refine ⟨2 * (absoluteSteinSlopeConstant : ℝ), by positivity, ?_⟩
  intro n a ε hnorm hregular
  have h := independent_sum_abs_expectation_le
    (Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)
    (fun i (x : BoolCube n) ↦ a i * boolToSign (x i))
    (fun i ↦ measurable_weighted_uniformBoolCoordinate (a i) i)
    (fun i ↦ memLp_weighted_uniformBoolCoordinate (a i) i 2)
    (iIndepFun_weighted_uniformBoolCoordinate a)
    (fun i ↦ integral_weighted_uniformBoolCoordinate (a i) i)
    (fun i ↦ integrable_abs_cube_weighted_uniformBoolCoordinate (a i) i)
    (by simpa only [integral_sq_weighted_uniformBoolCoordinate] using hnorm)
  rw [GaussianSpace.integral_uniformBool_pi_eq_expect, two_mul_standardGaussianPDF_zero] at h
  simp_rw [integral_abs_cube_weighted_uniformBoolCoordinate] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (by simpa only [hnorm, mul_one] using sum_abs_cube_le_max_mul_sum_sq a hregular)
    (by positivity))

end BooleanAnalysis.ThresholdFunctions

