/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MaskedComparison
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.SmallNoise
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.Angles

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Uniform conditional comparison for regular threshold sums

## Main definitions

The existing mask-retained coefficient mass and Gaussian agreement profile
are reused.

## Main results

The masked absolute-comparison probability is uniformly within a constant
times the square root of coefficient regularity of the Gaussian profile,
including masks with zero variance in one class.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §5.2, Theorem 5.17.
-/
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace BooleanAnalysis.ThresholdFunctions
/-- For normalized coefficients, flipped mass complements retained mass. -/
private lemma true_mask_mass_eq {n : ℕ} (a : Fin n → ℝ) (mask : BoolCube n)
    (hnorm : ∑ i, a i ^ 2 = 1) :
    (∑ i, if mask i = true then a i ^ 2 else 0) = 1 - maskRetainedMass a mask := by
  have hs : (∑ i, if mask i = true then a i ^ 2 else 0) +
      maskRetainedMass a mask = 1 := by
    rw [maskRetainedMass_eq, ← Finset.sum_add_distrib, ← hnorm]
    apply Finset.sum_congr rfl
    intro i _
    cases mask i <;> simp
  linarith
/-- A variance share at least `ε > 0` makes `ε / sqrt A` at most `sqrt ε`. -/
private lemma div_sqrt_le_sqrt_of_le {ε A : ℝ} (hε : 0 < ε) (hA : ε ≤ A) :
    ε / Real.sqrt A ≤ Real.sqrt ε := by
  have hroot := Real.sqrt_le_sqrt hA
  have hsq := Real.sq_sqrt hε.le
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (hε.trans_le hA))).2
  nlinarith [mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg ε)]
/-- Every mask gives an absolute-comparison probability within a universal
constant times `sqrt ε` of its Gaussian agreement profile, for normalized
`ε`-regular coefficients with `0 < ε ≤ 1/4`. [OD14, Thm. 5.17]

**Proof sketch.** If either coefficient mass is at most `ε`, concentration
of the larger sum and the square-root endpoint bound for the Gaussian profile
control the error. Otherwise both standard deviations exceed `sqrt ε`, so
the two scalar Berry--Esseen errors are at most a constant times `sqrt ε`.
The upper-endpoint case uses the complementary strict event, bounded by the
inclusive reversed comparison, so ties cause no difficulty. -/
lemma rademacherPair_abs_comparison_error_uniform {n : ℕ} (a : Fin n → ℝ)
    (mask : BoolCube n) {ε : ℝ} (hε : 0 < ε) (hεsmall : ε ≤ 1 / 4)
    (hnorm : ∑ i, a i ^ 2 = 1) (hregular : ∀ i, |a i| ≤ ε) :
    |((Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)
      {x : BoolCube n | |maskedRademacherSum a mask true x| ≤
        |maskedRademacherSum a mask false x|}).toReal -
      (1 / 2 + Real.arcsin (2 * maskRetainedMass a mask - 1) / Real.pi)| ≤
      (4 * (140 + 2 * (2 + (standardGaussianPDF 0)⁻¹)) +
        4 * standardGaussianPDF 0 + 4) * Real.sqrt ε := by
  let μ := Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure
  let A := maskRetainedMass a mask
  let P := (μ {x : BoolCube n | |maskedRademacherSum a mask true x| ≤
    |maskedRademacherSum a mask false x|}).toReal
  let G := 1 / 2 + Real.arcsin (2 * A - 1) / Real.pi
  let B := 140 + 2 * (2 + (standardGaussianPDF 0)⁻¹)
  have hB : 0 ≤ B := by
    have hp := (standardGaussianPDF_pos 0).le
    dsimp [B]
    positivity
  have hpdf := (standardGaussianPDF_pos 0).le
  have hA0 : 0 ≤ A := maskRetainedMass_nonneg a mask
  have hA1 : A ≤ 1 := (maskRetainedMass_le_sum_sq a mask).trans_eq hnorm
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hP1 : P ≤ 1 := by
    have h := measureReal_mono (μ := μ) (Set.subset_univ
      {x : BoolCube n | |maskedRademacherSum a mask true x| ≤
        |maskedRademacherSum a mask false x|})
    simpa only [measureReal_univ_eq_one] using h
  have hG0 : 0 ≤ G := gaussian_agreement_profile_nonneg A
  have hG1 : G ≤ 1 := gaussian_agreement_profile_le_one A
  have hroot : ε ≤ Real.sqrt ε := by
    have hs := Real.sq_sqrt hε.le
    have hn := Real.sqrt_nonneg ε
    nlinarith
  have hr0 := Real.sqrt_nonneg ε
  change |P - G| ≤ (4 * B + 4 * standardGaussianPDF 0 + 4) * Real.sqrt ε
  by_cases hlo : A ≤ ε
  · have hl : (1 / 4 : ℝ) ≤ ∑ i, if mask i = true then a i ^ 2 else 0 := by
      rw [true_mask_mass_eq a mask hnorm]
      change (1 / 4 : ℝ) ≤ 1 - A
      linarith
    have hs := masked_rademacher_small_window_le a mask true hε.le hregular hl
    simp only [Bool.not_true] at hs
    rw [← maskRetainedMass_eq a mask] at hs
    change P ≤ 4 * standardGaussianPDF 0 * Real.sqrt A + 4 * B * ε at hs
    have hg : G ≤ 2 * Real.sqrt A := gaussian_agreement_profile_le_two_sqrt ⟨hA0,hA1⟩
    have hroots := Real.sqrt_le_sqrt hlo
    have hh1 := mul_le_mul_of_nonneg_left hroots (show 0 ≤ 4 * standardGaussianPDF 0 by positivity)
    have hh2 := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 4 * B by positivity)
    rw [abs_le]
    constructor <;> nlinarith
  · by_cases hhi : 1 - A ≤ ε
    · have hl : (1 / 4 : ℝ) ≤ ∑ i, if mask i = false then a i ^ 2 else 0 := by
        rw [← maskRetainedMass_eq a mask]
        change (1 / 4 : ℝ) ≤ A
        linarith
      have hs := masked_rademacher_small_window_le a mask false hε.le hregular hl
      simp only [Bool.not_false] at hs
      rw [true_mask_mass_eq a mask hnorm] at hs
      let E : Set (BoolCube n) := {x | |maskedRademacherSum a mask true x| ≤
        |maskedRademacherSum a mask false x|}
      have hE : MeasurableSet E := measurableSet_le
        (measurable_maskedRademacherSum a mask true).abs
        (measurable_maskedRademacherSum a mask false).abs
      have hsub : Eᶜ ⊆ {x : BoolCube n | |maskedRademacherSum a mask false x| ≤
          |maskedRademacherSum a mask true x|} := by
        intro x hx
        change ¬|maskedRademacherSum a mask true x| ≤
          |maskedRademacherSum a mask false x| at hx
        exact (lt_of_not_ge hx).le
      have hc := measureReal_mono (μ := μ) hsub
      rw [measureReal_compl hE, measureReal_univ_eq_one] at hc
      change 1 - P ≤ (μ {x : BoolCube n | |maskedRademacherSum a mask false x| ≤
        |maskedRademacherSum a mask true x|}).toReal at hc
      have hg : 1 - G ≤ 2 * Real.sqrt (1 - A) :=
        one_sub_gaussian_agreement_profile_le_two_sqrt ⟨hA0,hA1⟩
      have hroots := Real.sqrt_le_sqrt hhi
      have hh1 := mul_le_mul_of_nonneg_left hroots (show 0 ≤ 4 * standardGaussianPDF 0 by positivity)
      have hh2 := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 4 * B by positivity)
      change (μ {x : BoolCube n | |maskedRademacherSum a mask false x| ≤
        |maskedRademacherSum a mask true x|}).toReal ≤
          4 * standardGaussianPDF 0 * Real.sqrt (1 - A) + 4 * B * ε at hs
      rw [abs_le]
      constructor <;> nlinarith
    · have hpos : 0 < maskRetainedMass a mask := hε.trans (lt_of_not_ge hlo)
      have hlt : maskRetainedMass a mask < 1 := by
        change A < 1
        linarith [lt_of_not_ge hhi]
      have hs := rademacherPair_abs_comparison_arcsin_error a mask hε.le hnorm hregular hpos hlt
      change |P - G| ≤ 2 * B * ε *
        (1 / Real.sqrt A + 1 / Real.sqrt (1 - A)) at hs
      have hd1 := div_sqrt_le_sqrt_of_le hε (le_of_not_ge hlo)
      have hd2 := div_sqrt_le_sqrt_of_le hε (le_of_not_ge hhi)
      have hsum := add_le_add hd1 hd2
      have hm := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * B by positivity)
      have he : 2 * B * ε * (1 / Real.sqrt A + 1 / Real.sqrt (1 - A)) =
          2 * B * (ε / Real.sqrt A + ε / Real.sqrt (1 - A)) := by ring
      rw [he] at hs
      nlinarith
end BooleanAnalysis.ThresholdFunctions

