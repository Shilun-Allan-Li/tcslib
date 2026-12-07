/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.Rademacher
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.BerryEsseen

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Distribution-function bounds for regular Rademacher sums

## Main definitions

Weighted Boolean signs and the standard Gaussian cdf are reused.

## Main results

Normalized and scaled weighted-sign sums satisfy the Berry--Esseen cdf bound
with error proportional to their largest coefficient divided by their standard
deviation.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §5.2, Berry--Esseen theorem.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace BooleanAnalysis.ThresholdFunctions
/-- The cdf error of a normalized weighted-sign sum is at most a universal
constant times its largest coefficient. [OD14, §5.2, Berry--Esseen theorem]

**Proof sketch.** The sign coordinates are centered and independent. Their
third absolute moments sum to at most the coefficient bound, so the independent
sum estimate bounds the Kolmogorov distance and hence every cdf error. -/
lemma rademacher_cdf_error_le {n : ℕ} (a : Fin n → ℝ) {ε : ℝ}
    (hnorm : ∑ i, a i ^ 2 = 1) (hregular : ∀ i, |a i| ≤ ε) (t : ℝ) :
    |((Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)
      {x : BoolCube n | (∑ i, a i * boolToSign (x i)) ≤ t}).toReal -
      standardGaussianCDF t| ≤ (140 + 2 * (2 + (standardGaussianPDF 0)⁻¹)) * ε := by
  let μ := Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure
  let W : BoolCube n → ℝ := fun x ↦ ∑ i, a i * boolToSign (x i)
  have hW : Measurable W := Finset.measurable_sum _
    (fun i _ ↦ measurable_weighted_uniformBoolCoordinate (a i) i)
  letI := μ.isProbabilityMeasure_map hW.aemeasurable
  letI : IsProbabilityMeasure standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    infer_instance
  have h := kolmogorovDistance_sum_le μ
    (fun i (x : BoolCube n) ↦ a i * boolToSign (x i))
    (iIndepFun_weighted_uniformBoolCoordinate a)
    (fun i ↦ measurable_weighted_uniformBoolCoordinate (a i) i)
    (fun i ↦ integrable_abs_cube_weighted_uniformBoolCoordinate (a i) i)
    (fun i ↦ integral_weighted_uniformBoolCoordinate (a i) i)
    (by dsimp [μ]; simpa only [integral_sq_weighted_uniformBoolCoordinate] using hnorm)
  have he := abs_measure_Iic_sub_le_kolmogorovDistance (μ.map W) standardGaussianMeasure t
  rw [Measure.map_apply hW measurableSet_Iic, ← standardGaussianCDF_eq] at he
  exact he.trans (h.trans (mul_le_mul_of_nonneg_left
    (by dsimp [μ]; simpa only [integral_abs_cube_weighted_uniformBoolCoordinate, hnorm, mul_one]
      using sum_abs_cube_le_max_mul_sum_sq a hregular)
    (by have hp := (standardGaussianPDF_pos 0).le; positivity)))

/-- With positive standard deviation `σ`, the cdf error is bounded by the
largest coefficient divided by `σ`. [OD14, §5.2, Berry--Esseen theorem]

**Proof sketch.** Divide the coefficients and the threshold by `σ`, apply the
normalized cdf estimate, and multiply the threshold comparison back. -/
lemma rademacher_cdf_error_le_scaled {n : ℕ} (a : Fin n → ℝ) {ε σ : ℝ}
    (hσ : 0 < σ) (hnorm : ∑ i, a i ^ 2 = σ ^ 2)
    (hregular : ∀ i, |a i| ≤ ε) (t : ℝ) :
    |((Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)
      {x : BoolCube n | (∑ i, a i * boolToSign (x i)) ≤ t}).toReal -
      standardGaussianCDF (t / σ)| ≤
        (140 + 2 * (2 + (standardGaussianPDF 0)⁻¹)) * (ε / σ) := by
  have hnorm' : ∑ i, (a i / σ) ^ 2 = 1 := by
    simp_rw [div_pow, ← Finset.sum_div, hnorm, div_self (pow_ne_zero 2 hσ.ne')]
  have hregular' (i : Fin n) : |a i / σ| ≤ ε / σ := by
    rw [abs_div, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (hregular i) hσ.le
  have h := rademacher_cdf_error_le (fun i ↦ a i / σ) hnorm' hregular' (t / σ)
  have he : {x : BoolCube n | (∑ i, (a i / σ) * boolToSign (x i)) ≤ t / σ} =
      {x : BoolCube n | (∑ i, a i * boolToSign (x i)) ≤ t} := by
    ext x
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_le_div_iff_of_pos_right hσ
  rw [he] at h
  exact h
end BooleanAnalysis.ThresholdFunctions
