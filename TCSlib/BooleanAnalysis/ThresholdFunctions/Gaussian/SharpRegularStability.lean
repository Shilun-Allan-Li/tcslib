/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.AnchoredMaskComparison
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.AnchoredMoments
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.ThresholdMaskStability

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# A variance-sensitive Gaussian stability estimate

## Main definitions

The retained-mass mask and its induced Gaussian correlation are reused.

## Main results

A regular homogeneous threshold has Gaussian stability error bounded by a
universal constant times `ε / sqrt (1-ρ²)`. Equal coefficients then give the
inverse-square-root arity scale needed for majority.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §5.2, Theorems 5.17--5.18.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace BooleanAnalysis.ThresholdFunctions

/-- The Gaussian stability error of a regular homogeneous threshold admits a
variance-sensitive bound linear in its coefficient regularity. [OD14, §5.2]

**Proof sketch.** Anchor each conditional mask comparison at the mean retained
variance share. Average its deviation term using the exact mask variance.
The sharper angular estimate anchored at `ρ` controls the Gaussian mixture by
its first absolute correlation deviation. Both errors have the stated scale. -/
theorem regular_ltf_stability_sharp :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {n : ℕ} {f : BooleanFunc n} (a : Fin n → ℝ) {ε ρ : ℝ},
      IsHomogeneousLinearThresholdRepresentation f a →
      (∑ i : Fin n, a i ^ 2 = 1) → (∀ i, |a i| ≤ ε) → |ρ| < 1 →
      |noiseStability ρ f - (2 / Real.pi) * Real.arcsin ρ| ≤
        C * ε / Real.sqrt (1 - ρ ^ 2) := by
  let B : ℝ := 140 + 2 * (2 + (standardGaussianPDF 0)⁻¹)
  have hB : 0 ≤ B := by
    dsimp [B]
    have hp := standardGaussianPDF_pos 0
    positivity
  refine ⟨32 * B + 10, by positivity, ?_⟩
  intro n f a ε ρ hf hnorm hregular hρ
  classical
  have hε : 0 ≤ ε := (regularity_pos_of_sum_sq_eq_one a hnorm hregular).le
  have hρmem : ρ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(abs_lt.mp hρ).1.le, (abs_lt.mp hρ).2.le⟩
  have hu : 0 < 1 - ρ ^ 2 := by nlinarith [(abs_lt.mp hρ).1, (abs_lt.mp hρ).2]
  let p : ℝ := (1 + ρ) / 2
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [p]
    constructor <;> linarith [(abs_lt.mp hρ).1, (abs_lt.mp hρ).2]
  have hpq : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hroot : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hu
  have hrootpq : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr hpq
  have hscale : 1 - ρ ^ 2 = 4 * (p * (1 - p)) := by dsimp [p]; ring
  have hsqrt : Real.sqrt (1 - ρ ^ 2) = 2 * Real.sqrt (p * (1 - p)) := by
    rw [hscale, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hfourth : (∑ i, a i ^ 4) ≤ ε ^ 2 := by
    simpa only [hnorm, mul_one] using sum_fourth_le_max_sq_mul_sum_sq a hregular
  have hvarA : (∑ mask : BoolCube n, noiseMaskWeight ρ mask *
      (maskRetainedMass a mask - p) ^ 2) ≤ ε ^ 2 * (p * (1 - p)) := by
    have h := sum_noiseMaskWeight_sq_centered_retainedMass ρ a
    rw [hnorm, mul_one] at h
    calc
      _ = ((1 - ρ ^ 2) / 4) * ∑ i, a i ^ 4 := h
      _ ≤ ((1 - ρ ^ 2) / 4) * ε ^ 2 :=
        mul_le_mul_of_nonneg_left hfourth (by positivity)
      _ = _ := by rw [hscale]; ring
  have hvarX : (∑ mask : BoolCube n, noiseMaskWeight ρ mask *
      (2 * maskRetainedMass a mask - 1 - ρ) ^ 2) ≤ ε ^ 2 * (1 - ρ ^ 2) := by
    rw [sum_noiseMaskWeight_sq_correlation ρ a hnorm]
    exact (mul_le_mul_of_nonneg_left hfourth hu.le).trans_eq (mul_comm _ _)
  let μ := Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure
  let P (mask : BoolCube n) : ℝ :=
    (μ {x : BoolCube n | |maskedRademacherSum a mask true x| ≤
      |maskedRademacherSum a mask false x|}).toReal
  have hconditional : (∑ mask : BoolCube n, noiseMaskWeight ρ mask *
      |P mask - (1 / 2 + Real.arcsin (2 * maskRetainedMass a mask - 1) / Real.pi)|) ≤
        (16 * B + 4) * ε / Real.sqrt (1 - ρ ^ 2) := by
    calc
      _ ≤ (8 * B + 2) * ε / Real.sqrt (p * (1 - p)) :=
        sum_mul_anchored_error_le (noiseMaskWeight ρ) (maskRetainedMass a)
          (fun mask ↦ |P mask - (1 / 2 + Real.arcsin
            (2 * maskRetainedMass a mask - 1) / Real.pi)|)
          (noiseMaskWeight_nonneg hρmem) (sum_noiseMaskWeight ρ) hp hε hB hvarA
          (fun mask ↦ rademacherPair_abs_comparison_error_anchored a mask hε hnorm hregular hp)
      _ = _ := by rw [hsqrt]; field_simp; ring
  have hmain := signed_mixture_error_le (noiseMaskWeight ρ)
    (fun mask ↦ 2 * maskRetainedMass a mask - 1) P
    (noiseMaskWeight_nonneg hρmem) (sum_noiseMaskWeight ρ) hconditional
    (sum_mul_abs_arcsin_sub_le_pi_mul (noiseMaskWeight ρ)
      (fun mask ↦ 2 * maskRetainedMass a mask - 1)
      (noiseMaskWeight_nonneg hρmem) (sum_noiseMaskWeight ρ)
      (maskRetainedMass_correlation_mem a hnorm) hρ hε hvarX)
  rw [noiseStability_homogeneous_ltf_eq_sum_mask_probability a hf ρ]
  apply hmain.trans
  have hrootle : Real.sqrt (1 - ρ ^ 2) ≤ 1 := by
    nlinarith [Real.sq_sqrt hu.le, sq_nonneg ρ, hroot.le]
  have hεdiv : ε ≤ ε / Real.sqrt (1 - ρ ^ 2) :=
    (le_div_iff₀ hroot).mpr (by nlinarith [mul_nonneg hε (sub_nonneg.mpr hrootle)])
  calc
    _ = (32 * B + 8) * ε / Real.sqrt (1 - ρ ^ 2) + 2 * ε := by field_simp; ring
    _ ≤ (32 * B + 8) * ε / Real.sqrt (1 - ρ ^ 2) +
        2 * (ε / Real.sqrt (1 - ρ ^ 2)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hεdiv (by norm_num)) _
    _ = _ := by ring

end BooleanAnalysis.ThresholdFunctions
