/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MaskedRademacher

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Masked comparison formula for threshold stability

## Main definitions

The existing homogeneous threshold representations and complementary masked
Rademacher sums are reused.

## Main results

The stability of a homogeneous threshold function is twice the mask-averaged
absolute comparison probability minus one. The representation's nonvanishing
condition removes threshold ties.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §5.2, Theorem 5.17.
-/
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace BooleanAnalysis.ThresholdFunctions
/-- For nonzero sum and difference, the two threshold signs agree precisely
when the difference component has smaller absolute value. [OD14, §5.2]

**Proof sketch.** Compare the product `(u+v)(u-v)=u²-v²` with zero, then use
the signs of its two nonzero factors. -/
lemma thresholdSign_add_mul_sub {u v : ℝ} (hp : u + v ≠ 0) (hm : u - v ≠ 0) :
    thresholdSign (u + v) * thresholdSign (u - v) =
      if |v| ≤ |u| then 1 else -1 := by
  have he : |v| ≤ |u| ↔ 0 ≤ (u + v) * (u - v) := by
    constructor
    · intro h
      nlinarith [sq_abs u, sq_abs v, abs_nonneg u, abs_nonneg v]
    · intro h
      nlinarith [sq_abs u, sq_abs v, abs_nonneg u, abs_nonneg v]
  by_cases h1 : 0 ≤ u + v <;> by_cases h2 : 0 ≤ u - v
  · rw [thresholdSign_of_nonneg h1, thresholdSign_of_nonneg h2,
      if_pos (he.mpr (mul_nonneg h1 h2))]
    norm_num
  · rw [thresholdSign_of_nonneg h1, thresholdSign_of_neg (lt_of_not_ge h2)]
    have h1' : 0 < u + v := lt_of_le_of_ne h1 (Ne.symm hp)
    rw [if_neg (fun h ↦ not_le_of_gt (mul_neg_of_pos_of_neg h1' (lt_of_not_ge h2)) (he.mp h))]
    norm_num
  · rw [thresholdSign_of_neg (lt_of_not_ge h1), thresholdSign_of_nonneg h2]
    have h2' : 0 < u - v := lt_of_le_of_ne h2 (Ne.symm hm)
    rw [if_neg (fun h ↦ not_le_of_gt (mul_neg_of_neg_of_pos (lt_of_not_ge h1) h2') (he.mp h))]
    norm_num
  · rw [thresholdSign_of_neg (lt_of_not_ge h1), thresholdSign_of_neg (lt_of_not_ge h2),
      if_pos (he.mpr (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h1) (le_of_not_ge h2)))]
    norm_num
/-- For a fixed noise mask, the threshold product expectation is twice the
absolute comparison probability of its complementary sums minus one.
[OD14, §5.2]

**Proof sketch.** The original and flipped linear forms are the sum and
difference of the complementary masked sums. Their nonvanishing turns the
product of their signs into a signed comparison indicator, which is integrated. -/
lemma expect_homogeneous_ltf_maskFlip_eq {n : ℕ} {f : BooleanFunc n} (a : Fin n → ℝ)
    (hf : IsHomogeneousLinearThresholdRepresentation f a) (mask : BoolCube n) :
    expect (fun x ↦ f x * f (maskFlip mask x)) =
      2 * ((Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)
        {x : BoolCube n | |maskedRademacherSum a mask true x| ≤
          |maskedRademacherSum a mask false x|}).toReal - 1 := by
  let μ := Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure
  let A : Set (BoolCube n) := {x | |maskedRademacherSum a mask true x| ≤
    |maskedRademacherSum a mask false x|}
  have hA : MeasurableSet A := measurableSet_le
    (measurable_maskedRademacherSum a mask true).abs
    (measurable_maskedRademacherSum a mask false).abs
  have hp (x : BoolCube n) :
      f x * f (maskFlip mask x) = 2 * A.indicator (fun _ ↦ (1 : ℝ)) x - 1 := by
    have hnonzero1 :
        maskedRademacherSum a mask false x + maskedRademacherSum a mask true x ≠ 0 := by
      rw [maskedRademacherSum_add]
      exact hf.2 x
    have hnonzero2 :
        maskedRademacherSum a mask false x - maskedRademacherSum a mask true x ≠ 0 := by
      rw [maskedRademacherSum_sub]
      exact hf.2 (maskFlip mask x)
    rw [hf.1]
    change thresholdSign (∑ i, a i * boolToSign (x i)) *
      thresholdSign (∑ i, a i * boolToSign (maskFlip mask x i)) = _
    rw [← maskedRademacherSum_add a mask x, ← maskedRademacherSum_sub a mask x,
      thresholdSign_add_mul_sub hnonzero1 hnonzero2]
    change (if x ∈ A then (1 : ℝ) else -1) = _
    by_cases hx : x ∈ A <;> norm_num [hx]
  rw [← GaussianSpace.integral_uniformBool_pi_eq_expect]
  simp_rw [hp]
  rw [integral_sub (((integrable_const (1 : ℝ)).indicator hA).const_mul 2)
      (integrable_const (1 : ℝ)), integral_const_mul,
    integral_indicator_const (1 : ℝ) hA, integral_const,
    measureReal_univ_eq_one, one_smul, smul_eq_mul, mul_one]
  rfl
/-- Homogeneous threshold stability is twice the mask-averaged absolute
comparison probability minus one, for every real correlation. [OD14, §5.2]

**Proof sketch.** Substitute the fixed-mask indicator formula into the noise
selector identity. The mask weights sum to one. -/
lemma noiseStability_homogeneous_ltf_eq_sum_mask_probability {n : ℕ}
    {f : BooleanFunc n} (a : Fin n → ℝ)
    (hf : IsHomogeneousLinearThresholdRepresentation f a) (ρ : ℝ) :
    noiseStability ρ f = 2 * (∑ mask : BoolCube n, noiseMaskWeight ρ mask *
      ((Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)
        {x : BoolCube n | |maskedRademacherSum a mask true x| ≤
          |maskedRademacherSum a mask false x|}).toReal) - 1 := by
  rw [noiseStability_eq_sum_maskFlip]
  simp_rw [expect_homogeneous_ltf_maskFlip_eq a hf, mul_sub, mul_one,
    Finset.sum_sub_distrib, sum_noiseMaskWeight]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro mask _
  ring
end BooleanAnalysis.ThresholdFunctions

