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
# Moments of independent noise masks

## Main definitions

* `maskRetainedMass`: the squared coefficient mass retained by a noise mask.

## Main results

Product factorization computes the mean and variance of retained mass. Under
coefficient regularity, the induced correlation has mean-square deviation at
most the squared regularity parameter.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §2.4 and §5.2.
-/
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace BooleanAnalysis.ThresholdFunctions
/-- Mask-weighted expectations of coordinate products factor into two-point expectations. [OD14, §2.4]

**Proof sketch.** Combine the coordinate weight and test factors, then factor the sum over all masks into a product of Boolean sums. -/
lemma sum_noiseMaskWeight_mul_prod {n : ℕ} (ρ : ℝ) (g : Fin n → Bool → ℝ) :
    (∑ mask : BoolCube n, noiseMaskWeight ρ mask * ∏ i, g i (mask i)) =
      ∏ i, ((1 + ρ) / 2 * g i false + (1 - ρ) / 2 * g i true) := by
  simp_rw [noiseMaskWeight_eq, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) ↦
    (if b then (1 - ρ) / 2 else (1 + ρ) / 2) * g i b)]
  apply Finset.prod_congr rfl
  intro i _
  simp [add_comm]
/-- A single mask coordinate has retention probability `(1+ρ)/2`. [OD14, §2.4] -/
lemma sum_noiseMaskWeight_mul_coordinate {n : ℕ} (ρ : ℝ) (i : Fin n) (g : Bool → ℝ) :
    (∑ mask : BoolCube n, noiseMaskWeight ρ mask * g (mask i)) =
      (1 + ρ) / 2 * g false + (1 - ρ) / 2 * g true := by
  have h := sum_noiseMaskWeight_mul_prod ρ
    (fun j b ↦ if j = i then g b else 1)
  have hone : (1 + ρ) / 2 + (1 - ρ) / 2 = 1 := by ring
  have hl (mask : BoolCube n) :
      (∏ j, if j = i then g (mask j) else 1) = g (mask i) := by simp
  have hr : (∏ j : Fin n, ((1 + ρ) / 2 * (if j = i then g false else 1) +
      (1 - ρ) / 2 * (if j = i then g true else 1))) =
      (1 + ρ) / 2 * g false + (1 - ρ) / 2 * g true := by
    have he (j : Fin n) :
        (1 + ρ) / 2 * (if j = i then g false else 1) +
        (1 - ρ) / 2 * (if j = i then g true else 1) =
        if j = i then (1 + ρ) / 2 * g false + (1 - ρ) / 2 * g true else 1 := by
      split_ifs <;> simp_all
    simp_rw [he]
    simp
  simpa only [hl, hr] using h
/-- Two distinct mask coordinates are independent under the product weights. [OD14, §2.4]

**Proof sketch.** Apply product factorization with nonconstant factors only at the two selected coordinates. -/
lemma sum_noiseMaskWeight_mul_two_coordinates {n : ℕ} (ρ : ℝ) (i j : Fin n)
    (hij : i ≠ j) (g h : Bool → ℝ) :
    (∑ mask : BoolCube n, noiseMaskWeight ρ mask * (g (mask i) * h (mask j))) =
      ((1 + ρ) / 2 * g false + (1 - ρ) / 2 * g true) *
        ((1 + ρ) / 2 * h false + (1 - ρ) / 2 * h true) := by
  have ht := sum_noiseMaskWeight_mul_prod ρ
    (fun k b ↦ (if k = i then g b else 1) * (if k = j then h b else 1))
  have hl (mask : BoolCube n) : (∏ k : Fin n,
      (if k = i then g (mask k) else 1) * (if k = j then h (mask k) else 1)) =
      g (mask i) * h (mask j) := by
    rw [Finset.prod_mul_distrib]
    simp
  have hone : (1 + ρ) / 2 + (1 - ρ) / 2 = 1 := by ring
  have hr (k : Fin n) :
      (1 + ρ) / 2 * ((if k = i then g false else 1) * (if k = j then h false else 1)) +
      (1 - ρ) / 2 * ((if k = i then g true else 1) * (if k = j then h true else 1)) =
      (if k = i then (1 + ρ) / 2 * g false + (1 - ρ) / 2 * g true else 1) *
        (if k = j then (1 + ρ) / 2 * h false + (1 - ρ) / 2 * h true else 1) := by
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all
  simp_rw [hl, hr, Finset.prod_mul_distrib] at ht
  simpa using ht
/-- The squared coefficient mass on the coordinates retained by a noise mask. -/
noncomputable def maskRetainedMass {n : ℕ} (a : Fin n → ℝ) (mask : BoolCube n) : ℝ :=
  ∑ i, if mask i = false then a i ^ 2 else 0
/-- The retained mass is the sum of squared coefficients at false mask coordinates. -/
lemma maskRetainedMass_eq {n : ℕ} (a : Fin n → ℝ) (mask : BoolCube n) :
    maskRetainedMass a mask = ∑ i, if mask i = false then a i ^ 2 else 0 := rfl
/-- Retained mass is a sum of squared coefficients times retention indicators. -/
lemma maskRetainedMass_eq_sum_mul {n : ℕ} (a : Fin n → ℝ) (mask : BoolCube n) :
    maskRetainedMass a mask =
      ∑ i, a i ^ 2 * (if mask i = false then (1 : ℝ) else 0) := by
  rw [maskRetainedMass_eq]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring
/-- The mean retained mass is the retention probability times total squared coefficient mass. [OD14, §5.2]

**Proof sketch.** Exchange the coefficient and mask sums and use the one-coordinate retention mean. -/
lemma sum_noiseMaskWeight_mul_retainedMass {n : ℕ} (ρ : ℝ) (a : Fin n → ℝ) :
    (∑ mask : BoolCube n, noiseMaskWeight ρ mask * maskRetainedMass a mask) =
      ((1 + ρ) / 2) * ∑ i, a i ^ 2 := by
  simp_rw [maskRetainedMass_eq_sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (i : Fin n) :
      (∑ mask : BoolCube n, noiseMaskWeight ρ mask *
        (a i ^ 2 * (if mask i = false then (1 : ℝ) else 0))) =
      a i ^ 2 * ((1 + ρ) / 2) := by
    have ht := sum_noiseMaskWeight_mul_coordinate ρ i
      (fun b ↦ if b = false then (1 : ℝ) else 0)
    simp at ht
    rw [← ht, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro mask _
    split_ifs <;> ring
  simp_rw [he]
  apply Finset.sum_congr rfl
  intro i _
  ring
/-- Centered retention indicators have variance `(1-ρ²)/4` and zero off-diagonal covariance. [OD14, §2.4] -/
private lemma sum_noiseMaskWeight_centered_retention_pair {n : ℕ} (ρ : ℝ) (i j : Fin n) :
    (∑ mask : BoolCube n, noiseMaskWeight ρ mask *
      (((if mask i = false then (1 : ℝ) else 0) - (1 + ρ) / 2) *
        ((if mask j = false then (1 : ℝ) else 0) - (1 + ρ) / 2))) =
      if i = j then (1 - ρ ^ 2) / 4 else 0 := by
  by_cases hij : i = j
  · subst j
    have h := sum_noiseMaskWeight_mul_coordinate ρ i
      (fun b ↦ ((if b = false then (1 : ℝ) else 0) - (1 + ρ) / 2) ^ 2)
    rw [if_pos rfl]
    simp at h
    simpa only [pow_two] using h.trans (by ring)
  · rw [if_neg hij]
    have h := sum_noiseMaskWeight_mul_two_coordinates ρ i j hij
      (fun b ↦ (if b = false then (1 : ℝ) else 0) - (1 + ρ) / 2)
      (fun b ↦ (if b = false then (1 : ℝ) else 0) - (1 + ρ) / 2)
    simp at h
    exact h.trans (by ring)
/-- A weighted second moment of a finite sum expands into its pairwise products. -/
private lemma weighted_sum_sq_eq_triple_sum {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (w : Ω → ℝ) (f : ι → Ω → ℝ) :
    (∑ x, w x * (∑ i, f i x) ^ 2) =
      ∑ i, ∑ j, ∑ x, w x * (f i x * f j x) := by
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
/-- The variance of the retained coefficient mass is `(1-ρ²)/4` times the sum of fourth powers. [OD14, §5.2]

**Proof sketch.** Expand the centered square as pairwise coordinate products. Independence eliminates the distinct-coordinate terms, leaving only the Bernoulli variances. -/
lemma sum_noiseMaskWeight_sq_centered_retainedMass {n : ℕ} (ρ : ℝ) (a : Fin n → ℝ) :
    (∑ mask : BoolCube n, noiseMaskWeight ρ mask *
      (maskRetainedMass a mask - ((1 + ρ) / 2) * (∑ i, a i ^ 2)) ^ 2) =
      ((1 - ρ ^ 2) / 4) * ∑ i, a i ^ 4 := by
  have hcenter (mask : BoolCube n) :
      maskRetainedMass a mask - ((1 + ρ) / 2) * (∑ i, a i ^ 2) =
      ∑ i, a i ^ 2 * ((if mask i = false then (1 : ℝ) else 0) - (1 + ρ) / 2) := by
    rw [maskRetainedMass_eq_sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hcenter]
  rw [weighted_sum_sq_eq_triple_sum]
  have he (i j : Fin n) :
      (∑ mask : BoolCube n, noiseMaskWeight ρ mask *
        (a i ^ 2 * ((if mask i = false then (1 : ℝ) else 0) - (1 + ρ) / 2) *
          (a j ^ 2 * ((if mask j = false then (1 : ℝ) else 0) - (1 + ρ) / 2)))) =
      a i ^ 2 * a j ^ 2 * (if i = j then (1 - ρ ^ 2) / 4 else 0) := by
    rw [← sum_noiseMaskWeight_centered_retention_pair ρ i j, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro mask _
    ring
  simp_rw [he]
  have hs (i : Fin n) :
      (∑ j : Fin n, a i ^ 2 * a j ^ 2 *
        (if i = j then (1 - ρ ^ 2) / 4 else 0)) =
      ((1 - ρ ^ 2) / 4) * a i ^ 4 := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  simp_rw [hs]
  rw [← Finset.mul_sum]

/-- Retained squared coefficient mass is nonnegative. -/
lemma maskRetainedMass_nonneg {n : ℕ} (a : Fin n → ℝ) (mask : BoolCube n) :
    0 ≤ maskRetainedMass a mask := by
  rw [maskRetainedMass_eq]
  exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
/-- Retained mass is at most the total squared coefficient mass. -/
lemma maskRetainedMass_le_sum_sq {n : ℕ} (a : Fin n → ℝ) (mask : BoolCube n) :
    maskRetainedMass a mask ≤ ∑ i, a i ^ 2 := by
  rw [maskRetainedMass_eq]
  exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> nlinarith [sq_nonneg (a i)]
/-- Fourth powers sum to at most the squared coefficient bound times the total squared coefficient mass. [OD14, §5.2] -/
lemma sum_fourth_le_max_sq_mul_sum_sq {n : ℕ} (a : Fin n → ℝ) {ε : ℝ}
    (hbound : ∀ i, |a i| ≤ ε) :
    ∑ i, a i ^ 4 ≤ ε ^ 2 * ∑ i, a i ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hs : a i ^ 2 ≤ ε ^ 2 := by
    have hnonneg : 0 ≤ ε := (abs_nonneg _).trans (hbound i)
    nlinarith [sq_abs (a i), hbound i, abs_nonneg (a i)]
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (a i))]
/-- For normalized coefficients, the mask's induced correlation `2A-1` has mean-square deviation `(1-ρ²)Σaᵢ⁴` from `ρ`. [OD14, §5.2]

**Proof sketch.** Rescale the retained-mass variance by the square of two. -/
lemma sum_noiseMaskWeight_sq_correlation {n : ℕ} (ρ : ℝ) (a : Fin n → ℝ)
    (hnorm : ∑ i, a i ^ 2 = 1) :
    (∑ mask : BoolCube n, noiseMaskWeight ρ mask *
      (2 * maskRetainedMass a mask - 1 - ρ) ^ 2) =
      (1 - ρ ^ 2) * ∑ i, a i ^ 4 := by
  have h := sum_noiseMaskWeight_sq_centered_retainedMass ρ a
  rw [hnorm, mul_one] at h
  have he (mask : BoolCube n) :
      noiseMaskWeight ρ mask * (2 * maskRetainedMass a mask - 1 - ρ) ^ 2 =
      4 * (noiseMaskWeight ρ mask * (maskRetainedMass a mask - (1 + ρ) / 2) ^ 2) := by ring
  simp_rw [he]
  rw [← Finset.mul_sum, h]
  ring
/-- For normalized regular coefficients, the mask's induced correlation has mean-square deviation at most `ε²`. [OD14, §5.2]

**Proof sketch.** Bound the fourth-power sum by regularity and use `0 ≤ 1-ρ² ≤ 1`. -/
lemma sum_noiseMaskWeight_sq_correlation_le {n : ℕ} {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (a : Fin n → ℝ)
    (hnorm : ∑ i, a i ^ 2 = 1) {ε : ℝ} (hbound : ∀ i, |a i| ≤ ε) :
    (∑ mask : BoolCube n, noiseMaskWeight ρ mask *
      (2 * maskRetainedMass a mask - 1 - ρ) ^ 2) ≤ ε ^ 2 := by
  rw [sum_noiseMaskWeight_sq_correlation ρ a hnorm]
  have hfourth := sum_fourth_le_max_sq_mul_sum_sq a hbound
  rw [hnorm, mul_one] at hfourth
  have hm : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  calc
    _ ≤ (1 - ρ ^ 2) * ε ^ 2 := mul_le_mul_of_nonneg_left hfourth hm
    _ ≤ ε ^ 2 := by nlinarith [sq_nonneg ρ, sq_nonneg ε, mul_nonneg (sq_nonneg ρ) (sq_nonneg ε)]
/-- For normalized coefficients, the induced mask correlation lies in `[-1,1]`. -/
lemma maskRetainedMass_correlation_mem {n : ℕ} (a : Fin n → ℝ)
    (hnorm : ∑ i, a i ^ 2 = 1) (mask : BoolCube n) :
    2 * maskRetainedMass a mask - 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  have h0 := maskRetainedMass_nonneg a mask
  have h1 := maskRetainedMass_le_sum_sq a mask
  rw [hnorm] at h1
  exact ⟨by linarith, by linarith⟩

end BooleanAnalysis.ThresholdFunctions

