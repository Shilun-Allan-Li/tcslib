/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.Stein

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Remainders in the half-line Stein equation

## Main definitions

The explicit half-line Stein solution and its selected slope are reused.

## Main results

Slope increments separate into a smooth term and a threshold-crossing indicator.

## References

* [CGS11] Louis H. Y. Chen, Larry Goldstein, and Qi-Man Shao,
  *Normal Approximation by Stein's Method*, Springer, 2011, Chapter 2,
  Lemma 2.3 and §2.3.1.
-/

open MeasureTheory

namespace BooleanAnalysis.ThresholdFunctions

/-- A lower-half-line indicator can change over an increment only when the
starting point is within the increment length of the threshold. -/
private lemma abs_halfline_indicator_sub_le (z x t : ℝ) :
    |(if x + t ≤ z then (1 : ℝ) else 0) - (if x ≤ z then 1 else 0)| ≤
      if |x - z| ≤ |t| then 1 else 0 := by
  by_cases hw : |x - z| ≤ |t|
  · rw [if_pos hw]
    split_ifs <;> norm_num
  · rw [if_neg hw]
    by_cases hx : x ≤ z <;> by_cases hxt : x + t ≤ z
    · simp only [if_pos hx, if_pos hxt, sub_self, abs_zero, le_refl]
    · exfalso
      apply hw
      rw [abs_le]
      constructor <;> linarith [le_abs_self t, neg_le_abs t, abs_nonneg t]
    · exfalso
      apply hw
      rw [abs_le]
      constructor <;> linarith [le_abs_self t, neg_le_abs t, abs_nonneg t]
    · simp only [if_neg hx, if_neg hxt, sub_self, abs_zero, le_refl]

/-- Slope increments are bounded by the smooth product increment and an
indicator that the starting point lies within the increment length of the
threshold. [CGS11, Lemma 2.3 and §2.3.1]

**Proof sketch.** Substitute the Stein slope formula. Its Gaussian cdf constant
cancels; the product term satisfies the existing increment estimate, and the
remaining half-line indicator changes only near its threshold. -/
lemma abs_steinIndicatorSlope_sub_le (z x t : ℝ) :
    |steinIndicatorSlope z (x + t) - steinIndicatorSlope z x| ≤
      (2 * |x| + (2 + (standardGaussianPDF 0)⁻¹)) * |t| +
        (if |x - z| ≤ |t| then 1 else 0) := by
  calc
    _ = |((x + t) * steinIndicator z (x + t) - x * steinIndicator z x) +
        ((if x + t ≤ z then 1 else 0) - (if x ≤ z then 1 else 0))| := by
      rw [steinIndicatorSlope_eq, steinIndicatorSlope_eq]
      congr 1
      ring
    _ ≤ |(x + t) * steinIndicator z (x + t) - x * steinIndicator z x| +
        |(if x + t ≤ z then (1 : ℝ) else 0) - (if x ≤ z then 1 else 0)| := abs_add_le _ _
    _ ≤ _ := add_le_add (abs_mul_steinIndicator_sub_le z x t)
      (abs_halfline_indicator_sub_le z x t)

/-- On a segment of radius `r`, the slope increment is bounded by a common
smooth term and a common threshold-crossing indicator. [CGS11, §2.3.1] -/
lemma abs_steinIndicatorSlope_sub_le_of_le_radius (z x y r : ℝ)
    (hyr : |y - x| ≤ r) :
    |steinIndicatorSlope z y - steinIndicatorSlope z x| ≤
      (2 * |x| + (2 + (standardGaussianPDF 0)⁻¹)) * r +
        (if |x - z| ≤ r then 1 else 0) := by
  have hK : 0 ≤ 2 * |x| + (2 + (standardGaussianPDF 0)⁻¹) :=
    by have hp := standardGaussianPDF_pos 0; positivity
  have hind : (if |x - z| ≤ |y - x| then (1 : ℝ) else 0) ≤
      if |x - z| ≤ r then 1 else 0 := by
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact False.elim (h₂ (h₁.trans hyr))
    · norm_num
    · rfl
  simpa only [add_sub_cancel] using
    (abs_steinIndicatorSlope_sub_le z x (y - x)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hyr hK) hind)

/-- The first-order Stein remainder has a quadratic smooth term and a linear
threshold-crossing term. [CGS11, Lemma 2.3 and §2.3.1]

**Proof sketch.** Express the defect as the integral of the slope increment by
the fundamental theorem of calculus. Every point between the endpoints is at
most `|t|` from the starting point, so the common slope bound can be integrated
over an interval of length `|t|`. -/
lemma abs_steinIndicator_taylor_defect_le (z x t : ℝ) :
    |steinIndicator z (x + t) - steinIndicator z x - t * steinIndicatorSlope z x| ≤
      (2 * |x| + (2 + (standardGaussianPDF 0)⁻¹)) * |t| ^ 2 +
        |t| * (if |x - z| ≤ |t| then 1 else 0) := by
  have hid : (∫ y in x..x + t, steinIndicatorSlope z y - steinIndicatorSlope z x) =
      steinIndicator z (x + t) - steinIndicator z x - t * steinIndicatorSlope z x := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_steinIndicatorSlope z x (x + t))
      intervalIntegrable_const, integral_steinIndicatorSlope,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x) (b := x + t)
    (f := fun y ↦ steinIndicatorSlope z y - steinIndicatorSlope z x)
    (C := (2 * |x| + (2 + (standardGaussianPDF 0)⁻¹)) * |t| +
      (if |x - z| ≤ |t| then 1 else 0)) (fun y hy ↦ by
        apply abs_steinIndicatorSlope_sub_le_of_le_radius
        rcases Set.mem_uIoc.mp hy with hy | hy
        · rw [abs_of_nonneg (by linarith : 0 ≤ y - x),
            abs_of_nonneg (by linarith : 0 ≤ t)]
          linarith [hy.1, hy.2]
        · rw [abs_of_nonpos (by linarith : y - x ≤ 0),
            abs_of_nonpos (by linarith : t ≤ 0)]
          linarith [hy.1, hy.2])
  rw [hid, Real.norm_eq_abs, add_sub_cancel_left] at h
  convert h using 1
  ring

end BooleanAnalysis.ThresholdFunctions
