/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.Angles
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Angular approximation of finite correlation mixtures

## Main definitions

The inverse sine and normalized nonnegative finite weights are used directly.

## Main results

A second-moment estimate for random correlations yields a square-root estimate
for the mean error in Gaussian angular probabilities, uniformly at the endpoints.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §5.2, Sheppard's formula.
-/

open scoped BigOperators
namespace BooleanAnalysis.ThresholdFunctions
/-- The square-root moment inequality for normalized nonnegative weights. -/
private lemma sum_mul_sqrt_le {ι : Type*} [Fintype ι] (w X : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hX : ∀ i, 0 ≤ X i) (hw1 : ∑ i, w i = 1) :
    ∑ i, w i * Real.sqrt (X i) ≤ Real.sqrt (∑ i, w i * X i) := by
  have hsq := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (R := ℝ) Finset.univ
    (r := fun i ↦ w i * Real.sqrt (X i)) (f := w) (g := fun i ↦ w i * X i)
    (fun i _ ↦ hw i) (fun i _ ↦ mul_nonneg (hw i) (hX i)) (fun i _ ↦ by
      rw [mul_pow, Real.sq_sqrt (hX i)]
      ring)
  rw [hw1, one_mul] at hsq
  have hs : 0 ≤ ∑ i, w i * X i := Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hw i) (hX i))
  have hroot := Real.sq_sqrt hs
  have hpos := Real.sqrt_nonneg (∑ i, w i * X i)
  nlinarith

/-- A normalized nonnegative weighted first absolute moment is bounded by the
square root of its second moment. [OD14, §5.2, moment estimates] -/
lemma sum_mul_abs_le_sqrt_sum_sq {ι : Type*} [Fintype ι] (w X : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∑ i, w i * |X i| ≤ Real.sqrt (∑ i, w i * X i ^ 2) := by
  simpa only [Real.sqrt_sq_eq_abs] using sum_mul_sqrt_le w (fun i ↦ X i ^ 2)
    hw (fun _ ↦ sq_nonneg _) hw1

/-- A finite mixture whose correlation has small second moment around `r` has
small mean angular error. [OD14, §5.2, Gaussian angular comparison]

**Proof sketch.** The square-root continuity bound reduces the angular error
to the mean square root of the correlation deviation. Cauchy--Schwarz twice
bounds this by the square root of the supplied second-moment scale. -/
lemma sum_mul_abs_arcsin_sub_le {ι : Type*} [Fintype ι] (w X : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hX : ∀ i, X i ∈ Set.Icc (-1 : ℝ) 1) {r ε : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hε : 0 ≤ ε)
    (hvar : ∑ i, w i * (X i - r) ^ 2 ≤ ε ^ 2) :
    ∑ i, w i * |Real.arcsin (X i) - Real.arcsin r| ≤ Real.pi * Real.sqrt ε := by
  have hfirst : ∑ i, w i * |X i - r| ≤ ε := by
    have h := sum_mul_sqrt_le w (fun i ↦ (X i - r) ^ 2) hw
      (fun _ ↦ sq_nonneg _) hw1
    simp only [Real.sqrt_sq_eq_abs] at h
    exact h.trans ((Real.sqrt_le_sqrt hvar).trans_eq (Real.sqrt_sq hε))
  calc
    _ ≤ ∑ i, w i * (Real.pi * Real.sqrt |X i - r|) :=
      Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
        (abs_arcsin_sub_le_pi_mul_sqrt (hX i) hr) (hw i))
    _ = Real.pi * ∑ i, w i * Real.sqrt |X i - r| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ Real.pi * Real.sqrt (∑ i, w i * |X i - r|) :=
      mul_le_mul_of_nonneg_left
        (sum_mul_sqrt_le w (fun i ↦ |X i - r|) hw (fun _ ↦ abs_nonneg _) hw1)
        Real.pi_pos.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfirst) Real.pi_pos.le
/-- Separate conditional-probability and angular errors bound the error of a
signed Gaussian mixture. [OD14, §5.2]

**Proof sketch.** Expand each summand around its Gaussian angular profile,
apply the triangle inequality, and sum the two supplied weighted error bounds. -/
lemma signed_mixture_error_le {ι : Type*} [Fintype ι]
    (w X P : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {r δ η : ℝ}
    (happroxSum : (∑ i, w i * |P i - (1 / 2 + Real.arcsin (X i) / Real.pi)|) ≤ δ)
    (hangle : (∑ i, w i * |Real.arcsin (X i) - Real.arcsin r|) ≤ η) :
    |2 * (∑ i, w i * P i) - 1 - (2 / Real.pi) * Real.arcsin r| ≤
      2 * δ + (2 / Real.pi) * η := by
  have hid : 2 * (∑ i, w i * P i) - 1 - (2 / Real.pi) * Real.arcsin r =
      ∑ i, w i * (2 * (P i - (1 / 2 + Real.arcsin (X i) / Real.pi)) +
        (2 / Real.pi) * (Real.arcsin (X i) - Real.arcsin r)) := by
    calc
      _ = ∑ i, w i * (2 * P i - 1 - (2 / Real.pi) * Real.arcsin r) := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul, hw1, one_mul]
        have hsum : (∑ i, w i * (2 * P i)) = 2 * ∑ i, w i * P i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hsum]
      _ = _ := Finset.sum_congr rfl (fun i _ ↦ by congr 1; ring)
  rw [hid]
  calc
    _ ≤ ∑ i, |w i * (2 * (P i - (1 / 2 + Real.arcsin (X i) / Real.pi)) +
        (2 / Real.pi) * (Real.arcsin (X i) - Real.arcsin r))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * (2 * |P i - (1 / 2 + Real.arcsin (X i) / Real.pi)| +
        (2 / Real.pi) * |Real.arcsin (X i) - Real.arcsin r|) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hw i)]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le)] using
        abs_add_le (2 * (P i - (1 / 2 + Real.arcsin (X i) / Real.pi)))
          ((2 / Real.pi) * (Real.arcsin (X i) - Real.arcsin r))
    _ = 2 * (∑ i, w i * |P i - (1 / 2 + Real.arcsin (X i) / Real.pi)|) +
        (2 / Real.pi) * ∑ i, w i * |Real.arcsin (X i) - Real.arcsin r| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ 2 * δ + (2 / Real.pi) * η :=
      add_le_add (mul_le_mul_of_nonneg_left happroxSum (by norm_num))
        (mul_le_mul_of_nonneg_left hangle (by positivity))

/-- Uniform conditional probability error and a correlation second-moment
estimate control the corresponding signed Gaussian mixture. [OD14, §5.2]

**Proof sketch.** Expand around the Gaussian profile at each correlation.
The conditional errors average to their uniform bound. The remaining inverse
sine errors are bounded by the angular second-moment estimate. -/
lemma signed_mixture_arcsin_error_le {ι : Type*} [Fintype ι]
    (w X P : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hX : ∀ i, X i ∈ Set.Icc (-1 : ℝ) 1) {r ε D : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hε : 0 ≤ ε)
    (hvar : ∑ i, w i * (X i - r) ^ 2 ≤ ε ^ 2)
    (happrox : ∀ i, |P i - (1 / 2 + Real.arcsin (X i) / Real.pi)| ≤
      D * Real.sqrt ε) :
    |2 * (∑ i, w i * P i) - 1 - (2 / Real.pi) * Real.arcsin r| ≤
      (2 * D + 2) * Real.sqrt ε := by
  have happroxSum : (∑ i, w i * |P i - (1 / 2 + Real.arcsin (X i) / Real.pi)|) ≤
      D * Real.sqrt ε := by
    calc
      _ ≤ ∑ i, w i * (D * Real.sqrt ε) :=
        Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (happrox i) (hw i))
      _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]
  calc
    _ ≤ 2 * (D * Real.sqrt ε) + (2 / Real.pi) * (Real.pi * Real.sqrt ε) :=
      signed_mixture_error_le w X P hw hw1 happroxSum
        (sum_mul_abs_arcsin_sub_le w X hw hw1 hX hr hε hvar)
    _ = _ := by field_simp

/-- A correlation mixture with variance at most `ε²(1-r²)` has mean angular
error at most `πε`. [OD14, §5.2, Gaussian angular comparison]

**Proof sketch.** Use the inverse-sine bound anchored at `r`. Weighted
Cauchy--Schwarz bounds the first absolute correlation deviation by its standard
deviation, which cancels the denominator in the anchored angular bound. -/
lemma sum_mul_abs_arcsin_sub_le_pi_mul {ι : Type*} [Fintype ι]
    (w X : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hX : ∀ i, X i ∈ Set.Icc (-1 : ℝ) 1) {r ε : ℝ}
    (hr : |r| < 1) (hε : 0 ≤ ε)
    (hvar : ∑ i, w i * (X i - r) ^ 2 ≤ ε ^ 2 * (1 - r ^ 2)) :
    ∑ i, w i * |Real.arcsin (X i) - Real.arcsin r| ≤ Real.pi * ε := by
  have hu : 0 < 1 - r ^ 2 := by nlinarith [(abs_lt.mp hr).1, (abs_lt.mp hr).2]
  have hroot : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr hu
  have hfirst : (∑ i, w i * |X i - r|) ≤ ε * Real.sqrt (1 - r ^ 2) := by
    have h := sum_mul_abs_le_sqrt_sum_sq w (fun i ↦ X i - r) hw hw1
    refine h.trans ((Real.sqrt_le_sqrt hvar).trans_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε]
  calc
    _ ≤ ∑ i, w i * (Real.pi * |X i - r| / Real.sqrt (1 - r ^ 2)) :=
      Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
        (abs_arcsin_sub_le_pi_mul_abs_sub_div_sqrt (hX i) hr) (hw i))
    _ = (Real.pi / Real.sqrt (1 - r ^ 2)) * ∑ i, w i * |X i - r| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (Real.pi / Real.sqrt (1 - r ^ 2)) * (ε * Real.sqrt (1 - r ^ 2)) :=
      mul_le_mul_of_nonneg_left hfirst (div_nonneg Real.pi_pos.le hroot.le)
    _ = _ := by field_simp

end BooleanAnalysis.ThresholdFunctions
