/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.AngularMoments

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Averaging conditional errors at a fixed variance share

## Main definitions

Finite normalized weights and the two complementary variance shares are used directly.

## Main results

An anchored conditional comparison estimate averages to an error proportional
to the coefficient bound divided by the square root of the variance product.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §5.2, normal approximation for regular threshold functions.
-/

open scoped BigOperators

namespace BooleanAnalysis.ThresholdFunctions

/-- Averaging an anchored conditional error uses only the second moment of its
variance share. [OD14, §5.2]

**Proof sketch.** Weighted Cauchy--Schwarz bounds the first absolute deviation
by `ε sqrt(p(1-p))`. Both inverse square roots in the smooth term are at most
`1/sqrt(p(1-p))`; the two reciprocal variance shares in the deviation term sum
to `1/(p(1-p))`. -/
lemma sum_mul_anchored_error_le {ι : Type*} [Fintype ι] (w A F : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {p ε B : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hvar : ∑ i, w i * (A i - p) ^ 2 ≤ ε ^ 2 * (p * (1 - p)))
    (herror : ∀ i, F i ≤ 4 * B * ε * (1 / Real.sqrt p + 1 / Real.sqrt (1 - p)) +
      2 * |A i - p| * (1 / p + 1 / (1 - p))) :
    ∑ i, w i * F i ≤ (8 * B + 2) * ε / Real.sqrt (p * (1 - p)) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have hpq : 0 < p * (1 - p) := mul_pos hp.1 hq
  have hroot : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr hpq
  have hfirst : ∑ i, w i * |A i - p| ≤ ε * Real.sqrt (p * (1 - p)) := by
    refine (sum_mul_abs_le_sqrt_sum_sq w (fun i ↦ A i - p) hw hw1).trans
      ((Real.sqrt_le_sqrt hvar).trans_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε]
  have hrecip : 1 / Real.sqrt p + 1 / Real.sqrt (1 - p) ≤
      2 / Real.sqrt (p * (1 - p)) := by
    have h₁ : 1 / Real.sqrt p ≤ 1 / Real.sqrt (p * (1 - p)) := by
      apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hp.1) hroot).mpr
      simpa only [one_mul] using Real.sqrt_le_sqrt
        (show p * (1 - p) ≤ p by nlinarith [sq_nonneg p])
    have h₂ : 1 / Real.sqrt (1 - p) ≤ 1 / Real.sqrt (p * (1 - p)) := by
      apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hq) hroot).mpr
      simpa only [one_mul] using Real.sqrt_le_sqrt
        (show p * (1 - p) ≤ 1 - p by nlinarith [sq_nonneg (1 - p)])
    convert add_le_add h₁ h₂ using 1
    ring
  have hinv : 1 / p + 1 / (1 - p) = 1 / (p * (1 - p)) := by
    field_simp [hp.1.ne', hq.ne']
    ring
  calc
    _ ≤ ∑ i, w i * (4 * B * ε * (1 / Real.sqrt p + 1 / Real.sqrt (1 - p)) +
        2 * |A i - p| * (1 / p + 1 / (1 - p))) :=
      Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (herror i) (hw i))
    _ = 4 * B * ε * (1 / Real.sqrt p + 1 / Real.sqrt (1 - p)) +
        2 * (∑ i, w i * |A i - p|) * (1 / p + 1 / (1 - p)) := by
      calc
        _ = ∑ i, (w i * (4 * B * ε * (1 / Real.sqrt p + 1 / Real.sqrt (1 - p))) +
            (2 * (1 / p + 1 / (1 - p))) * (w i * |A i - p|)) :=
          Finset.sum_congr rfl (fun i _ ↦ by ring)
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, ← Finset.mul_sum]
          ring
    _ ≤ 4 * B * ε * (2 / Real.sqrt (p * (1 - p))) +
        2 * (ε * Real.sqrt (p * (1 - p))) * (1 / p + 1 / (1 - p)) :=
      add_le_add (mul_le_mul_of_nonneg_left hrecip (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfirst (by norm_num))
          (add_nonneg (div_nonneg (by norm_num) hp.1.le)
            (div_nonneg (by norm_num) hq.le)))
    _ = _ := by
      have hfinal (R : ℝ) (hR : R ^ 2 = p * (1 - p)) (hR0 : R ≠ 0) :
          4 * B * ε * (2 / R) + 2 * (ε * R) * (1 / p + 1 / (1 - p)) =
            (8 * B + 2) * ε / R := by
        rw [hinv, ← hR]
        field_simp
        ring
      exact hfinal _ (Real.sq_sqrt hpq.le) hroot.ne'

end BooleanAnalysis.ThresholdFunctions
