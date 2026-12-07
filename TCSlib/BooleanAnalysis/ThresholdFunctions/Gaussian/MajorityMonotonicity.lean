/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MajorityRepresentation
import Mathlib.Algebra.BigOperators.Fin
set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Averaging and pivotal identities for odd majority

## Main definitions

* `majorityExtendTwo`: append two inputs to an odd-arity cube point.

## Main results

Averaging the two appended majority coordinates subtracts half the signed
central-margin indicator. The same indicator is the cube Laplacian of
majority divided by half the arity plus one half. These pointwise identities
provide the recursion used to compare adjacent odd majority dimensions,
without exact binomial Fourier coefficients.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §5.3.
-/

open scoped BigOperators
namespace BooleanAnalysis.ThresholdFunctions
/-- An odd coordinate-sign sum either equals one of the two central margins or has absolute value at least three. [OD14, §5.3]

**Proof sketch.** Count the true coordinates and use odd parity to exclude zero
and the open intervals between the four possible margin regimes. -/
lemma sum_boolToSign_odd_cases (k : ℕ) (x : BoolCube (2 * k + 1)) :
    (∑ i, boolToSign (x i)) ≤ -3 ∨ (∑ i, boolToSign (x i)) = -1 ∨
      (∑ i, boolToSign (x i)) = 1 ∨ 3 ≤ (∑ i, boolToSign (x i)) := by
  classical
  let c := (Finset.univ.filter fun i ↦ x i = false).card
  rw [sum_boolToSign_eq_twice_card_false_sub]
  change 2 * (c : ℝ) - (2 * k + 1 : ℕ) ≤ -3 ∨
    2 * (c : ℝ) - (2 * k + 1 : ℕ) = -1 ∨
    2 * (c : ℝ) - (2 * k + 1 : ℕ) = 1 ∨
    3 ≤ 2 * (c : ℝ) - (2 * k + 1 : ℕ)
  push_cast
  by_cases hlt : c < k
  · left
    have hh : (c : ℝ) + 1 ≤ k := by exact_mod_cast (show c + 1 ≤ k by omega)
    linarith
  by_cases heq : c = k
  · right; left
    rw [heq]
    ring
  by_cases heq1 : c = k + 1
  · right; right; left
    rw [heq1]
    push_cast
    ring
  · right; right; right
    have hh : (k : ℝ) + 2 ≤ c := by exact_mod_cast (show k + 2 ≤ c by omega)
    linarith
/-- The threshold sign equals its defining conditional expression. -/
private lemma thresholdSign_eq_ite (s : ℝ) :
    thresholdSign s = if 0 ≤ s then 1 else -1 := rfl
/-- Averaging two new independent signs changes a threshold only at the central margins. [OD14, §5.3]

**Proof sketch.** At margins at least three, all four extensions have the original sign. Evaluate the two central margins directly. -/
lemma thresholdSign_addTwo_average {s : ℝ}
    (hs : s ≤ -3 ∨ s = -1 ∨ s = 1 ∨ 3 ≤ s) :
    (thresholdSign (s + 2) + 2 * thresholdSign s + thresholdSign (s - 2)) / 4 =
      thresholdSign s - (if |s| = 1 then thresholdSign s / 2 else 0) := by
  rcases hs with hs | rfl | rfl | hs
  · have hn : s < 0 := by linarith
    rw [thresholdSign_of_neg (by linarith : s + 2 < 0),
      thresholdSign_of_neg hn, thresholdSign_of_neg (by linarith : s - 2 < 0),
      abs_of_neg hn, if_neg (by linarith)]
    norm_num
  · norm_num [thresholdSign_eq_ite]
  · norm_num [thresholdSign_eq_ite]
  · have hn : 0 ≤ s := by linarith
    rw [thresholdSign_of_nonneg (by linarith : 0 ≤ s + 2),
      thresholdSign_of_nonneg hn, thresholdSign_of_nonneg (by linarith : 0 ≤ s - 2),
      abs_of_nonneg hn, if_neg (by linarith)]
    norm_num
/-- Append two coordinates to an odd cube point, transporting the arity to the next odd majority dimension. -/
def majorityExtendTwo (k : ℕ) (x : BoolCube (2 * k + 1)) (b c : Bool) :
    BoolCube (2 * (k + 1) + 1) :=
  fun i ↦ (Fin.snoc (Fin.snoc x b) c : BoolCube ((2 * k + 1 + 1) + 1))
    (Fin.cast (show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega) i)
/-- The two-coordinate majority extension is the cast of the twice-appended cube point. -/
lemma majorityExtendTwo_apply (k : ℕ) (x : BoolCube (2 * k + 1)) (b c : Bool)
    (i : Fin (2 * (k + 1) + 1)) :
    majorityExtendTwo k x b c i =
      (Fin.snoc (Fin.snoc x b) c : BoolCube ((2 * k + 1 + 1) + 1))
        (Fin.cast (show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega) i) := rfl
/-- An arity cast preserves the sum of coordinate signs. -/
private lemma sum_sign_cast {n m : ℕ} (h : n = m) (x : BoolCube m) :
    (∑ i : Fin n, boolToSign (x (Fin.cast h i))) = ∑ i : Fin m, boolToSign (x i) := by
  subst m
  rfl
/-- Appending one Boolean coordinate adds its sign to the coordinate-sign sum. -/
lemma sum_boolToSign_snoc {n : ℕ} (x : BoolCube n) (b : Bool) :
    (∑ i : Fin (n + 1), boolToSign ((Fin.snoc x b : BoolCube (n + 1)) i)) =
      (∑ i, boolToSign (x i)) + boolToSign b := by
  rw [Fin.sum_univ_castSucc]
  simp
/-- Majority on a two-coordinate extension is the threshold sign of the old sum plus the two new signs. [OD14, §5.3] -/
lemma majority_extendTwo_eq_thresholdSign (k : ℕ) (x : BoolCube (2 * k + 1)) (b c : Bool) :
    majority (k + 1) (majorityExtendTwo k x b c) =
      thresholdSign ((∑ i, boolToSign (x i)) + boolToSign b + boolToSign c) := by
  rw [majority_eq_thresholdSign_sum]
  simp_rw [majorityExtendTwo_apply]
  rw [sum_sign_cast, sum_boolToSign_snoc, sum_boolToSign_snoc]
/-- Averaging the last two coordinates of the next odd majority subtracts half the signed central-margin indicator from the old majority. [OD14, §5.3]

**Proof sketch.** Express each extension as a threshold sign. The four Boolean pairs give increments two, zero, zero, and minus two; apply the central-margin average identity. -/
lemma majority_addTwo_average (k : ℕ) (x : BoolCube (2 * k + 1)) :
    (majority (k + 1) (majorityExtendTwo k x false false) +
      majority (k + 1) (majorityExtendTwo k x false true) +
      majority (k + 1) (majorityExtendTwo k x true false) +
      majority (k + 1) (majorityExtendTwo k x true true)) / 4 =
    majority k x - (if |∑ i, boolToSign (x i)| = 1 then majority k x / 2 else 0) := by
  simp_rw [majority_extendTwo_eq_thresholdSign]
  have h := thresholdSign_addTwo_average (sum_boolToSign_odd_cases k x)
  rw [majority_eq_thresholdSign_sum]
  change _ = thresholdSign (∑ i, boolToSign (x i)) -
    (if |∑ i, boolToSign (x i)| = 1 then thresholdSign (∑ i, boolToSign (x i)) / 2 else 0)
  rw [← h]
  simp only [boolToSign_false, boolToSign_true]
  rw [show (∑ i, boolToSign (x i)) + 1 + 1 = (∑ i, boolToSign (x i)) + 2 by ring,
    show (∑ i, boolToSign (x i)) + 1 + -1 = (∑ i, boolToSign (x i)) by ring,
    show (∑ i, boolToSign (x i)) + -1 + 1 = (∑ i, boolToSign (x i)) by ring,
    show (∑ i, boolToSign (x i)) + -1 + -1 = (∑ i, boolToSign (x i)) - 2 by ring]
  ring
/-- A bit flip updates exactly the selected coordinate to its negation. -/
private lemma flipBit_eq_update {n : ℕ} (x : BoolCube n) (i : Fin n) :
    flipBit x i = Function.update x i (!x i) := rfl
/-- A flipped coordinate has the negated input bit. -/
private lemma flipBit_self_eq (n : ℕ) (x : BoolCube n) (i : Fin n) :
    flipBit x i i = !x i := by simp [flipBit_eq_update]
/-- Flipping one input coordinate subtracts twice its sign from the coordinate-sign sum. -/
lemma sum_boolToSign_flipBit {n : ℕ} (x : BoolCube n) (i : Fin n) :
    (∑ j, boolToSign (flipBit x i j)) =
      (∑ j, boolToSign (x j)) - 2 * boolToSign (x i) := by
  classical
  have hd : (∑ j, (boolToSign (flipBit x i j) - boolToSign (x j))) =
      -2 * boolToSign (x i) := by
    rw [Finset.sum_eq_single i]
    · rw [flipBit_self_eq]
      cases x i <;> norm_num
    · intro j _ hji
      rw [flipBit_ne x i j hji.symm]
      ring
    · simp
  rw [Finset.sum_sub_distrib] at hd
  linarith
/-- At an odd margin, a coordinate flip contributes only when the margin has absolute value one. [OD14, §5.3] -/
lemma thresholdSign_pivotal_increment {s b : ℝ}
    (hs : s ≤ -3 ∨ s = -1 ∨ s = 1 ∨ 3 ≤ s) (hb : b = 1 ∨ b = -1) :
    (thresholdSign s - thresholdSign (s - 2 * b)) / 2 =
      if |s| = 1 then (thresholdSign s + b) / 2 else 0 := by
  rcases hs with hs | rfl | rfl | hs
  · have hn : s < 0 := by linarith
    have hb' : -1 ≤ b := by rcases hb with rfl | rfl <;> norm_num
    rw [thresholdSign_of_neg hn,
      thresholdSign_of_neg (by linarith : s - 2 * b < 0),
      abs_of_neg hn, if_neg (by linarith)]
    norm_num
  · rcases hb with rfl | rfl <;> norm_num [thresholdSign_eq_ite]
  · rcases hb with rfl | rfl <;> norm_num [thresholdSign_eq_ite]
  · have hn : 0 ≤ s := by linarith
    have hb' : b ≤ 1 := by rcases hb with rfl | rfl <;> norm_num
    rw [thresholdSign_of_nonneg hn,
      thresholdSign_of_nonneg (by linarith : 0 ≤ s - 2 * b),
      abs_of_nonneg hn, if_neg (by linarith)]
    norm_num
/-- A coordinate's majority flip difference is supported on the central margins. [OD14, §5.3] -/
lemma majority_flip_difference {k : ℕ} (x : BoolCube (2 * k + 1)) (i : Fin (2 * k + 1)) :
    (majority k x - majority k (flipBit x i)) / 2 =
      if |∑ j, boolToSign (x j)| = 1 then (majority k x + boolToSign (x i)) / 2 else 0 := by
  rw [majority_eq_thresholdSign_sum]
  change (thresholdSign (∑ j, boolToSign (x j)) -
      thresholdSign (∑ j, boolToSign (flipBit x i j))) / 2 =
    if |∑ j, boolToSign (x j)| = 1 then
      (thresholdSign (∑ j, boolToSign (x j)) + boolToSign (x i)) / 2 else 0
  rw [sum_boolToSign_flipBit]
  apply thresholdSign_pivotal_increment (sum_boolToSign_odd_cases k x)
  cases x i <;> simp
/-- The cube Laplacian of odd majority is the signed central-margin indicator times half the arity plus one half. [OD14, §5.3]

**Proof sketch.** Sum the coordinate pivotal increments. On a central margin, the coordinate-sign sum equals majority, so the sum simplifies to the stated multiple. -/
lemma majority_sum_flip_differences (k : ℕ) (x : BoolCube (2 * k + 1)) :
    (∑ i, (majority k x - majority k (flipBit x i)) / 2) =
      (k + 1 : ℝ) * (if |∑ i, boolToSign (x i)| = 1 then majority k x else 0) := by
  simp_rw [majority_flip_difference]
  by_cases hboundary : |∑ i, boolToSign (x i)| = 1
  · simp only [if_pos hboundary]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs : (∑ i, boolToSign (x i)) = majority k x := by
      have hc := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hboundary
      rw [majority_eq_thresholdSign_sum]
      change (∑ i, boolToSign (x i)) = thresholdSign (∑ i, boolToSign (x i))
      rcases hc with hc | hc <;> rw [hc] <;> norm_num [thresholdSign_eq_ite]
    rw [hs]
    push_cast
    ring
  · simp only [if_neg hboundary, Finset.sum_const_zero, mul_zero]
/-- Averaging the last two majority coordinates equals old majority minus its cube Laplacian divided by the old arity plus one. [OD14, §5.3]

**Proof sketch.** Substitute the pivotal Laplacian formula into the central-margin average identity. -/
lemma majority_addTwo_average_eq_flip_differences (k : ℕ) (x : BoolCube (2 * k + 1)) :
    (majority (k + 1) (majorityExtendTwo k x false false) +
      majority (k + 1) (majorityExtendTwo k x false true) +
      majority (k + 1) (majorityExtendTwo k x true false) +
      majority (k + 1) (majorityExtendTwo k x true true)) / 4 =
    majority k x -
      (∑ i, (majority k x - majority k (flipBit x i)) / 2) / (2 * (k + 1 : ℝ)) := by
  rw [majority_addTwo_average, majority_sum_flip_differences]
  split_ifs <;> field_simp
  ring

end BooleanAnalysis.ThresholdFunctions

