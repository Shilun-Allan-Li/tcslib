/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MaskedRademacher
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MaskMoments
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.RademacherCDF
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.ThresholdComparison
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.GaussianWindows
set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Conditional Gaussian comparison of masked sign sums

## Main definitions

The existing complementary masked Rademacher sums and scaled Gaussian maps
are reused.

## Main results

Scalar Berry--Esseen bounds compare the conditional absolute-value event to
its independent Gaussian window, with the sum of inverse standard deviations
as the explicit cost.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §5.2, Theorem 5.17.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace BooleanAnalysis.ThresholdFunctions
/-- Multiplication by a positive scale transforms the standard Gaussian cdf by dividing its argument. [OD14, §5.2] -/
lemma scaled_standardGaussian_cdf {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ((standardGaussianMeasure.map (fun z : ℝ ↦ σ * z)) (Set.Iic t)).toReal =
      standardGaussianCDF (t / σ) := by
  have hm : Measurable (fun z : ℝ ↦ σ * z) := measurable_id.const_mul σ
  rw [Measure.map_apply hm measurableSet_Iic,
    standardGaussianCDF_eq]
  congr 1
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_Iic]
  exact (le_div_iff₀' hσ).symm
/-- A masked weighted-sign sum satisfies the scalar Berry--Esseen cdf bound at its positive standard deviation. [OD14, §5.2]

**Proof sketch.** Set the coefficients outside the selected mask class to zero and apply the scaled Rademacher cdf estimate. -/
lemma masked_rademacher_cdf_error_le {n : ℕ} (a : Fin n → ℝ) (mask : BoolCube n)
    (b : Bool) {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hnorm : (∑ i, if mask i = b then a i ^ 2 else 0) = σ ^ 2)
    (hregular : ∀ i, |a i| ≤ ε) (t : ℝ) :
    |((Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)
      {x : BoolCube n | maskedRademacherSum a mask b x ≤ t}).toReal -
      standardGaussianCDF (t / σ)| ≤
        (140 + 2 * (2 + (standardGaussianPDF 0)⁻¹)) * (ε / σ) := by
  have hs : (∑ i, (if mask i = b then a i else 0) ^ 2) = σ ^ 2 := by
    simpa only [ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hnorm
  have hr (i : Fin n) : |if mask i = b then a i else 0| ≤ ε := by
    split_ifs
    · exact hregular i
    · simpa using hε
  exact rademacher_cdf_error_le_scaled (fun i ↦ if mask i = b then a i else 0) hσ hs hr t
/-- The absolute-value comparison of complementary masked sums is approximated by the corresponding independent scaled Gaussian comparison. [OD14, §5.2]

**Proof sketch.** The complementary sums are independent. Their scalar cdf errors control the independent comparison event with twice the sum of those errors. -/
lemma rademacherPair_abs_comparison_error_scaled {n : ℕ} (a : Fin n → ℝ)
    (mask : BoolCube n) {ε σ τ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ) (hτ : 0 < τ)
    (hfirst : (∑ i, if mask i = false then a i ^ 2 else 0) = σ ^ 2)
    (hsecond : (∑ i, if mask i = true then a i ^ 2 else 0) = τ ^ 2)
    (hregular : ∀ i, |a i| ≤ ε) :
    |((Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)
      {x : BoolCube n | |maskedRademacherSum a mask true x| ≤
        |maskedRademacherSum a mask false x|}).toReal -
      (((standardGaussianMeasure.map (fun z : ℝ ↦ σ * z)).prod
        (standardGaussianMeasure.map (fun z : ℝ ↦ τ * z)))
          {p : ℝ × ℝ | |p.2| ≤ |p.1|}).toReal| ≤
      2 * (140 + 2 * (2 + (standardGaussianPDF 0)⁻¹)) * ε * (1 / σ + 1 / τ) := by
  letI : IsProbabilityMeasure standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    infer_instance
  have hmσ : Measurable (fun z : ℝ ↦ σ * z) := measurable_id.const_mul σ
  have hmτ : Measurable (fun z : ℝ ↦ τ * z) := measurable_id.const_mul τ
  letI : IsProbabilityMeasure (standardGaussianMeasure.map (fun z : ℝ ↦ σ * z)) :=
    standardGaussianMeasure.isProbabilityMeasure_map hmσ.aemeasurable
  letI : IsProbabilityMeasure (standardGaussianMeasure.map (fun z : ℝ ↦ τ * z)) :=
    standardGaussianMeasure.isProbabilityMeasure_map hmτ.aemeasurable
  have hB : 0 ≤ 140 + 2 * (2 + (standardGaussianPDF 0)⁻¹) := by
    have h := (standardGaussianPDF_pos 0).le
    positivity
  have h := independent_abs_comparison_probability_le
    (Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)
    (measurable_maskedRademacherSum a mask false) (measurable_maskedRademacherSum a mask true)
    (indepFun_maskedRademacherSum a mask)
    (standardGaussianMeasure.map (fun z : ℝ ↦ σ * z))
    (standardGaussianMeasure.map (fun z : ℝ ↦ τ * z))
    (mul_nonneg hB (div_nonneg hε hσ.le)) (mul_nonneg hB (div_nonneg hε hτ.le))
    (fun t ↦ by rw [scaled_standardGaussian_cdf hσ]; exact
      masked_rademacher_cdf_error_le a mask false hε hσ hfirst hregular t)
    (fun t ↦ by rw [scaled_standardGaussian_cdf hτ]; exact
      masked_rademacher_cdf_error_le a mask true hε hτ hsecond hregular t)
  exact h.trans_eq (by ring)
/-- A window under the product of two scaled Gaussian laws equals the scaled window under the standard Gaussian product law. -/
lemma scaled_gaussian_prod_window_eq (σ τ : ℝ) :
    (((standardGaussianMeasure.map (fun z : ℝ ↦ σ * z)).prod
      (standardGaussianMeasure.map (fun z : ℝ ↦ τ * z)))
        {p : ℝ × ℝ | |p.2| ≤ |p.1|}).toReal =
    ((standardGaussianMeasure.prod standardGaussianMeasure)
      {p : ℝ × ℝ | |τ * p.2| ≤ |σ * p.1|}).toReal := by
  letI : IsProbabilityMeasure standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    infer_instance
  have hmσ : Measurable (fun z : ℝ ↦ σ * z) := measurable_id.const_mul σ
  have hmτ : Measurable (fun z : ℝ ↦ τ * z) := measurable_id.const_mul τ
  rw [Measure.map_prod_map _ _ hmσ hmτ,
    Measure.map_apply (hmσ.prodMap hmτ) (measurableSet_le measurable_snd.abs measurable_fst.abs)]
  rfl
/-- For a mask with both coefficient masses positive, the conditional absolute-value comparison has error at most twice the universal Berry--Esseen constant times the regularity bound and the sum of inverse standard deviations. [OD14, §5.2]

**Proof sketch.** The complementary squared coefficient masses sum to one. Use their positive square roots as scales in the independent comparison estimate. -/
lemma rademacherPair_abs_comparison_error {n : ℕ} (a : Fin n → ℝ)
    (mask : BoolCube n) {ε : ℝ} (hε : 0 ≤ ε)
    (hnorm : ∑ i, a i ^ 2 = 1) (hregular : ∀ i, |a i| ≤ ε)
    (hpositive : 0 < maskRetainedMass a mask) (hsmall : maskRetainedMass a mask < 1) :
    |((Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)
      {x : BoolCube n | |maskedRademacherSum a mask true x| ≤
        |maskedRademacherSum a mask false x|}).toReal -
      ((standardGaussianMeasure.prod standardGaussianMeasure)
        {p : ℝ × ℝ | |Real.sqrt (1 - maskRetainedMass a mask) * p.2| ≤
          |Real.sqrt (maskRetainedMass a mask) * p.1|}).toReal| ≤
      2 * (140 + 2 * (2 + (standardGaussianPDF 0)⁻¹)) * ε *
        (1 / Real.sqrt (maskRetainedMass a mask) +
          1 / Real.sqrt (1 - maskRetainedMass a mask)) := by
  have hfirst : (∑ i, if mask i = false then a i ^ 2 else 0) =
      Real.sqrt (maskRetainedMass a mask) ^ 2 := by
    rw [Real.sq_sqrt hpositive.le]
    exact (maskRetainedMass_eq a mask).symm
  have hsecond : (∑ i, if mask i = true then a i ^ 2 else 0) =
      Real.sqrt (1 - maskRetainedMass a mask) ^ 2 := by
    rw [Real.sq_sqrt (by linarith : 0 ≤ 1 - maskRetainedMass a mask)]
    have hs : (∑ i, if mask i = true then a i ^ 2 else 0) +
        maskRetainedMass a mask = 1 := by
      rw [maskRetainedMass_eq, ← Finset.sum_add_distrib, ← hnorm]
      apply Finset.sum_congr rfl
      intro i _
      cases mask i <;> simp
    linarith
  have h := rademacherPair_abs_comparison_error_scaled a mask hε
    (Real.sqrt_pos.mpr hpositive) (Real.sqrt_pos.mpr (by linarith))
    hfirst hsecond hregular
  rw [scaled_gaussian_prod_window_eq] at h
  exact h

/-- The conditional masked-sign comparison is within the scalar approximation
error of the Gaussian arcsine profile. [OD14, Thm. 5.17]

**Proof sketch.** Evaluate the independent scaled Gaussian window by its
angular formula in the preceding conditional comparison bound. -/
lemma rademacherPair_abs_comparison_arcsin_error {n : ℕ} (a : Fin n → ℝ)
    (mask : BoolCube n) {ε : ℝ} (hε : 0 ≤ ε)
    (hnorm : ∑ i, a i ^ 2 = 1) (hregular : ∀ i, |a i| ≤ ε)
    (hpositive : 0 < maskRetainedMass a mask) (hsmall : maskRetainedMass a mask < 1) :
    |((Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)
      {x : BoolCube n | |maskedRademacherSum a mask true x| ≤
        |maskedRademacherSum a mask false x|}).toReal -
      (1 / 2 + Real.arcsin (2 * maskRetainedMass a mask - 1) / Real.pi)| ≤
      2 * (140 + 2 * (2 + (standardGaussianPDF 0)⁻¹)) * ε *
        (1 / Real.sqrt (maskRetainedMass a mask) +
          1 / Real.sqrt (1 - maskRetainedMass a mask)) := by
  have h := rademacherPair_abs_comparison_error a mask hε hnorm hregular hpositive hsmall
  rw [gaussian_scaled_abs_window ⟨hpositive.le, hsmall.le⟩] at h
  exact h

end BooleanAnalysis.ThresholdFunctions

