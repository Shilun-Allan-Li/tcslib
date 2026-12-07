/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.UniformMaskComparison
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.ThresholdMaskStability
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.AngularMoments

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Gaussian noise stability of regular homogeneous thresholds

## Main definitions

The existing homogeneous threshold representation and noise mask law are reused.

## Main results

Regular homogeneous threshold functions have noise stability within a universal
constant times the square root of their coefficient bound of the Gaussian
arcsine value, uniformly over correlations in `(-1,1)`.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §5.2, Theorem 5.17.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace BooleanAnalysis.ThresholdFunctions

/-- A normalized regular homogeneous threshold has Gaussian noise stability
with a square-root error bound uniform over the correlation. [OD14, Thm. 5.17]

**Proof sketch.** Condition on the coordinate-flip mask. The retained and
flipped sums are independent, and their absolute comparison determines the
threshold agreement. Each conditional probability is uniformly close to its
Gaussian angular profile. The mask-induced correlation has second moment of
deviation at most `ε²`, which controls the average angular error. -/
theorem regular_ltf_stability_uniform :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {n : ℕ} {f : BooleanFunc n} (a : Fin n → ℝ) {ε ρ : ℝ},
      IsHomogeneousLinearThresholdRepresentation f a →
      (∑ i : Fin n, a i ^ 2 = 1) → (∀ i, |a i| ≤ ε) → |ρ| < 1 →
      |noiseStability ρ f - (2 / Real.pi) * Real.arcsin ρ| ≤ C * Real.sqrt ε := by
  let D : ℝ := 4 * (140 + 2 * (2 + (standardGaussianPDF 0)⁻¹)) +
    4 * standardGaussianPDF 0 + 4
  have hD : 2 ≤ D := by
    dsimp [D]
    have hp := standardGaussianPDF_pos 0
    have hi := inv_nonneg.mpr hp.le
    linarith
  refine ⟨2 * D + 2, by linarith, ?_⟩
  intro n f a ε ρ hf hnorm hregular hρ
  classical
  have hε : 0 < ε := regularity_pos_of_sum_sq_eq_one a hnorm hregular
  have hρmem : ρ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(abs_lt.mp hρ).1.le, (abs_lt.mp hρ).2.le⟩
  let μ := Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure
  let P (mask : BoolCube n) : ℝ :=
    (μ {x : BoolCube n | |maskedRademacherSum a mask true x| ≤
      |maskedRademacherSum a mask false x|}).toReal
  have happrox (mask : BoolCube n) :
      |P mask - (1 / 2 + Real.arcsin (2 * maskRetainedMass a mask - 1) / Real.pi)| ≤
        D * Real.sqrt ε := by
    by_cases hsmall : ε ≤ 1 / 4
    · exact rademacherPair_abs_comparison_error_uniform a mask hε hsmall hnorm hregular
    · have hP0 : 0 ≤ P mask := ENNReal.toReal_nonneg
      have hP1 : P mask ≤ 1 := by
        calc
          _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
          _ = 1 := measureReal_univ_eq_one
      have hprofile0 := gaussian_agreement_profile_nonneg (maskRetainedMass a mask)
      have hprofile1 := gaussian_agreement_profile_le_one (maskRetainedMass a mask)
      have hdiff :
          |P mask - (1 / 2 + Real.arcsin (2 * maskRetainedMass a mask - 1) / Real.pi)| ≤
            1 := by
        rw [abs_le]
        constructor <;> linarith
      have hsqrt : 1 / 2 ≤ Real.sqrt ε := by
        nlinarith [Real.sq_sqrt hε.le, Real.sqrt_nonneg ε]
      exact hdiff.trans ((show 1 ≤ 2 * Real.sqrt ε by linarith).trans
        (mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg ε)))
  rw [noiseStability_homogeneous_ltf_eq_sum_mask_probability a hf ρ]
  exact signed_mixture_arcsin_error_le (noiseMaskWeight ρ)
    (fun mask ↦ 2 * maskRetainedMass a mask - 1) P
    (noiseMaskWeight_nonneg hρmem) (sum_noiseMaskWeight ρ)
    (maskRetainedMass_correlation_mem a hnorm) hρmem hε.le
    (sum_noiseMaskWeight_sq_correlation_le hρmem a hnorm hregular) happrox

end BooleanAnalysis.ThresholdFunctions
