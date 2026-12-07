/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Basic

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# The normalized homogeneous representation of majority

## Main definitions

The existing odd-arity majority function and homogeneous linear threshold
representations are reused.

## Main results

Majority is the threshold sign of its coordinate-sign sum. Dividing every
coefficient by the square root of the odd input length yields a normalized,
nonvanishing homogeneous representation with equal coefficients.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §5.2, Theorem 5.18.
-/
open scoped BigOperators
namespace BooleanAnalysis.ThresholdFunctions
/-- The coordinate-sign sum is twice the number of false bits minus the
input length. [OD14, §1.1] -/
lemma sum_boolToSign_eq_twice_card_false_sub {n : ℕ} (x : BoolCube n) :
    (∑ i, boolToSign (x i)) =
      2 * ((Finset.univ.filter fun i ↦ x i = false).card : ℝ) - n := by
  classical
  have he (i : Fin n) : boolToSign (x i) =
      2 * (if x i = false then (1 : ℝ) else 0) - 1 := by
    cases x i <;> norm_num
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp
/-- A coordinate-sign sum of odd length cannot vanish. [OD14, §5.2]

**Proof sketch.** A vanishing sum would make twice an integer equal to the
odd input length. -/
lemma sum_boolToSign_odd_ne_zero (k : ℕ) (x : BoolCube (2 * k + 1)) :
    (∑ i, boolToSign (x i)) ≠ 0 := by
  rw [sum_boolToSign_eq_twice_card_false_sub]
  intro h
  have hi : 2 * (Finset.univ.filter fun i ↦ x i = false).card = 2 * k + 1 := by
    exact_mod_cast (sub_eq_zero.mp h)
  omega
/-- Majority is one exactly when more than half its bits are false. -/
private lemma majority_apply_eq_if (k : ℕ) (x : BoolCube (2 * k + 1)) :
    majority k x = if (Finset.univ.filter fun i ↦ x i = false).card > k then 1 else -1 := rfl
/-- Majority is the threshold sign of the sum of its coordinate signs.
[OD14, §5.2]

**Proof sketch.** Express the sum through the count of false bits and compare
that count with half the odd input length. -/
lemma majority_eq_thresholdSign_sum (k : ℕ) :
    majority k = (fun x : BoolCube (2 * k + 1) ↦ thresholdSign (∑ i, boolToSign (x i))) := by
  classical
  funext x
  rw [majority_apply_eq_if]
  by_cases hc : (Finset.univ.filter fun i ↦ x i = false).card > k
  · rw [if_pos hc, thresholdSign_of_nonneg]
    rw [sum_boolToSign_eq_twice_card_false_sub]
    have hh : (k : ℝ) + 1 ≤ ((Finset.univ.filter fun i ↦ x i = false).card : ℝ) := by
      exact_mod_cast (show k + 1 ≤ (Finset.univ.filter fun i ↦ x i = false).card by omega)
    push_cast
    linarith
  · rw [if_neg hc, thresholdSign_of_neg]
    rw [sum_boolToSign_eq_twice_card_false_sub]
    have hh : ((Finset.univ.filter fun i ↦ x i = false).card : ℝ) ≤ k := by
      exact_mod_cast (show (Finset.univ.filter fun i ↦ x i = false).card ≤ k by omega)
    push_cast
    linarith
/-- The common normalized majority coefficient is positive. -/
lemma majority_normalized_coefficient_pos (k : ℕ) :
    0 < 1 / Real.sqrt (2 * (k : ℝ) + 1) := by positivity
/-- Equal positive coefficients of magnitude `1 / sqrt (2k+1)` give a
homogeneous linear threshold representation of majority. [OD14, Thm. 5.18]

**Proof sketch.** Positive scaling preserves the threshold sign. Odd input
length ensures the original and scaled linear forms never vanish. -/
lemma majority_homogeneous_normalized (k : ℕ) :
    IsHomogeneousLinearThresholdRepresentation (majority k)
      (fun _ : Fin (2 * k + 1) ↦ 1 / Real.sqrt (2 * (k : ℝ) + 1)) := by
  constructor
  · rw [majority_eq_thresholdSign_sum]
    funext x
    rw [← Finset.mul_sum, thresholdSign_mul_of_pos (majority_normalized_coefficient_pos k)]
  · intro x
    rw [← Finset.mul_sum]
    exact mul_ne_zero (majority_normalized_coefficient_pos k).ne' (sum_boolToSign_odd_ne_zero k x)
/-- The squared coefficients of the normalized majority representation sum
to one. [OD14, Thm. 5.18] -/
lemma majority_normalized_coefficient_sq_sum (k : ℕ) :
    (∑ _ : Fin (2 * k + 1), (1 / Real.sqrt (2 * (k : ℝ) + 1)) ^ 2) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 1)]
  push_cast
  field_simp
/-- The normalized majority coefficient equals its absolute value. -/
lemma majority_normalized_coefficient_abs (k : ℕ) :
    |1 / Real.sqrt (2 * (k : ℝ) + 1)| = 1 / Real.sqrt (2 * (k : ℝ) + 1) :=
  abs_of_pos (majority_normalized_coefficient_pos k)
end BooleanAnalysis.ThresholdFunctions

