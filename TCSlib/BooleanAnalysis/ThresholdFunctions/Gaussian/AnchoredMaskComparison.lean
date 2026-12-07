/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MaskedComparison
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.Angles

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Mask comparison anchored at a prescribed variance

## Main definitions

The retained coefficient mass and Gaussian absolute-comparison profile are reused.

## Main results

The conditional Berry--Esseen error is bounded by inverse square roots at a
fixed interior anchor, plus a linear penalty for variance displacement.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, 2014, §5.2.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace BooleanAnalysis.ThresholdFunctions

/-- A variance at least one quarter of its anchor costs at most twice the
anchor's reciprocal standard deviation. [OD14, §5.2] -/
private lemma reciprocal_sqrt_le_of_quarter {A p : ℝ} (hp : 0 < p)
    (hA : p / 4 ≤ A) :
    1 / Real.sqrt A ≤ 2 / Real.sqrt p := by
  have hApos : 0 < A := by linarith
  have hs : Real.sqrt p ≤ 2 * Real.sqrt A := by
    nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt hApos.le,
      Real.sqrt_nonneg p, Real.sqrt_nonneg A]
  exact (div_le_div_iff₀ (Real.sqrt_pos.2 hApos) (Real.sqrt_pos.2 hp)).2 (by
    simpa using hs)

/-- Outside a quarter-anchor neighborhood, displacement pays a unit error.
[OD14, §5.2] -/
private lemma one_le_displacement_of_lt_quarter {A p : ℝ} (hp : 0 < p)
    (hA : A < p / 4) : 1 ≤ 2 * |A - p| / p := by
  rw [abs_of_neg (show A - p < 0 by linarith)]
  apply (le_div_iff₀ hp).2
  linarith

/-- Truncate an interior inverse-square-root estimate at one, keeping its
dependence at a fixed anchor. [OD14, §5.2]

**Proof sketch.** When both variances exceed one quarter of their anchors,
compare their square roots. Otherwise the displacement term alone exceeds
one. -/
private lemma anchored_inverse_sqrt_bound {F A p K : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hK : 0 ≤ K) (hF : F ≤ 1)
    (hinterior : 0 < A → A < 1 →
      F ≤ K * (1 / Real.sqrt A + 1 / Real.sqrt (1 - A))) :
    F ≤ 2 * K * (1 / Real.sqrt p + 1 / Real.sqrt (1 - p)) +
      2 * |A - p| * (1 / p + 1 / (1 - p)) := by
  have hq : 0 < 1 - p := sub_pos.2 hp.2
  have hp0 : 0 < p := hp.1
  have hmain : 0 ≤ 2 * K * (1 / Real.sqrt p + 1 / Real.sqrt (1 - p)) := by
    positivity
  have herr : 0 ≤ 2 * |A - p| * (1 / p + 1 / (1 - p)) := by positivity
  have hleft : 2 * |A - p| / p ≤
      2 * |A - p| * (1 / p + 1 / (1 - p)) := by
    calc
      _ ≤ 2 * |A - p| / p + 2 * |A - p| / (1 - p) :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  have hright : 2 * |A - p| / (1 - p) ≤
      2 * |A - p| * (1 / p + 1 / (1 - p)) := by
    calc
      _ ≤ 2 * |A - p| / p + 2 * |A - p| / (1 - p) :=
        le_add_of_nonneg_left (by positivity)
      _ = _ := by ring
  by_cases hA : p / 4 ≤ A
  · by_cases hAc : (1 - p) / 4 ≤ 1 - A
    · have hAi : 0 < A := by linarith [hp.1]
      have hAi' : A < 1 := by linarith
      have hs := add_le_add (reciprocal_sqrt_le_of_quarter hp.1 hA)
        (reciprocal_sqrt_le_of_quarter hq hAc)
      have hm := mul_le_mul_of_nonneg_left hs hK
      calc
        F ≤ K * (1 / Real.sqrt A + 1 / Real.sqrt (1 - A)) := hinterior hAi hAi'
        _ ≤ K * (2 / Real.sqrt p + 2 / Real.sqrt (1 - p)) := hm
        _ = 2 * K * (1 / Real.sqrt p + 1 / Real.sqrt (1 - p)) := by ring
        _ ≤ _ := le_add_of_nonneg_right herr
    · have hd := one_le_displacement_of_lt_quarter hq (lt_of_not_ge hAc)
      have heq : |(1 - A) - (1 - p)| = |A - p| := by
        rw [show (1 - A) - (1 - p) = -(A - p) by ring, abs_neg]
      rw [heq] at hd
      linarith
  · have hd := one_le_displacement_of_lt_quarter hp.1 (lt_of_not_ge hA)
    linarith

/-- The conditional sign comparison error is bounded at any interior
variance anchor. [OD14, §5.2]

**Proof sketch.** Both the probability and Gaussian angular profile lie in
the unit interval, so their distance is at most one. Apply the deterministic
anchor estimate to the interior conditional Berry--Esseen bound. -/
lemma rademacherPair_abs_comparison_error_anchored {n : ℕ} (a : Fin n → ℝ)
    (mask : BoolCube n) {ε p : ℝ} (hε : 0 ≤ ε)
    (hnorm : ∑ i, a i ^ 2 = 1) (hregular : ∀ i, |a i| ≤ ε)
    (hp : p ∈ Set.Ioo 0 1) :
    |((Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)
      {x : BoolCube n | |maskedRademacherSum a mask true x| ≤
        |maskedRademacherSum a mask false x|}).toReal -
      (1 / 2 + Real.arcsin (2 * maskRetainedMass a mask - 1) / Real.pi)| ≤
      4 * (140 + 2 * (2 + (standardGaussianPDF 0)⁻¹)) * ε *
        (1 / Real.sqrt p + 1 / Real.sqrt (1 - p)) +
      2 * |maskRetainedMass a mask - p| * (1 / p + 1 / (1 - p)) := by
  let μ := Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure
  let A := maskRetainedMass a mask
  let P := (μ {x : BoolCube n | |maskedRademacherSum a mask true x| ≤
    |maskedRademacherSum a mask false x|}).toReal
  let G := 1 / 2 + Real.arcsin (2 * A - 1) / Real.pi
  let B := 140 + 2 * (2 + (standardGaussianPDF 0)⁻¹)
  have hB : 0 ≤ B := by
    have hpdf := (standardGaussianPDF_pos 0).le
    dsimp [B]
    positivity
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hP1 : P ≤ 1 := by
    have h := measureReal_mono (μ := μ) (Set.subset_univ
      {x : BoolCube n | |maskedRademacherSum a mask true x| ≤
        |maskedRademacherSum a mask false x|})
    simpa only [measureReal_univ_eq_one] using h
  have hG0 : 0 ≤ G := gaussian_agreement_profile_nonneg A
  have hG1 : G ≤ 1 := gaussian_agreement_profile_le_one A
  have hF : |P - G| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have h := anchored_inverse_sqrt_bound (F := |P - G|) (A := A)
    (K := 2 * B * ε) hp (by positivity) hF (fun hpos hlt ↦
      rademacherPair_abs_comparison_arcsin_error a mask hε hnorm hregular hpos hlt)
  convert h using 1
  dsimp [P, G, A, μ, B]
  ring

end BooleanAnalysis.ThresholdFunctions

