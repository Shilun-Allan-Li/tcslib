/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MajorityFourierRecurrence
import TCSlib.BooleanAnalysis.ThresholdFunctions.Majority.CentralBinomial

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Exact odd-level Fourier coefficients of majority

## Main definitions

This module uses the existing majority function and Walsh characters.

## Main results

* `majority_fourierCoeff_card_odd`: the binomial formula for each odd Fourier coefficient.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  arXiv edition, 2021, §5.3.
-/

open scoped BigOperators

namespace BooleanAnalysis.ThresholdFunctions

/-- The half-difference in the last coordinate detects the middle Hamming slice.

**Proof sketch.** Express both restrictions as thresholds of the old coordinate-sign sum,
shifted by one with opposite signs. They differ exactly when the old sign sum vanishes,
which means there are exactly `m` false bits. -/
private lemma majority_diffLast (m : ℕ) (x : BoolCube (2 * m)) :
    Hypercontractivity.diffLast (majority m) x =
      if (Finset.univ.filter fun i ↦ x i = false).card = m then 1 else 0 := by
  rw [diffLast_apply_eq, majority_eq_thresholdSign_sum]
  simp only [sum_boolToSign_snoc, sum_boolToSign_eq_twice_card_false_sub, boolToSign_false,
    boolToSign_true, Nat.cast_mul, Nat.cast_ofNat]
  let a := (Finset.univ.filter fun i ↦ x i = false).card
  change (thresholdSign (2 * (a : ℝ) - 2 * m + 1) -
    thresholdSign (2 * (a : ℝ) - 2 * m + -1)) / 2 = if a = m then 1 else 0
  obtain ha | ha | ha := lt_trichotomy a m
  · have ha' : (a : ℝ) + 1 ≤ m := by exact_mod_cast ha
    rw [thresholdSign_of_neg (by linarith), thresholdSign_of_neg (by linarith), if_neg ha.ne]
    norm_num
  · have ha' : (a : ℝ) = m := by exact_mod_cast ha
    rw [thresholdSign_of_nonneg (by linarith), thresholdSign_of_neg (by linarith), if_pos ha]
    norm_num
  · have ha' : (m : ℝ) + 1 ≤ a := by exact_mod_cast ha
    rw [thresholdSign_of_nonneg (by linarith), thresholdSign_of_nonneg (by linarith),
      if_neg ha.ne']
    norm_num

private lemma chiS_univ_eq_pow_card_true {n : ℕ} (x : BoolCube n) :
    chiS Finset.univ x = (-1 : ℝ) ^ (Finset.univ.filter fun i ↦ x i = true).card := by
  rw [chiS_eq_product]
  have h (i : Fin n) : boolToSign (x i) = if x i = true then -1 else 1 := by
    cases hxi : x i <;> simp only [Bool.false_eq_true, if_false, if_true, boolToSign_false,
      boolToSign_true]
  simp only [h, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]

private lemma card_true_of_card_false {m : ℕ} {x : BoolCube (2 * m)}
    (hx : (Finset.univ.filter fun i ↦ x i = false).card = m) :
    (Finset.univ.filter fun i ↦ x i = true).card = m := by
  have he : (Finset.univ.filter fun i ↦ x i = true) =
      Finset.univ \ (Finset.univ.filter fun i ↦ x i = false) := by
    ext i
    simp
  rw [he, Finset.card_sdiff, Finset.inter_univ, hx, Finset.card_univ, Fintype.card_fin]
  omega

/-- A Hamming slice has binomial cardinality.

**Proof sketch.** Associate to a cube point its set of false coordinates. The inverse assigns
false on that set and true on its complement. -/
private lemma card_cube_slice (n a : ℕ) :
    (Finset.univ.filter fun x : BoolCube n ↦
      (Finset.univ.filter fun i ↦ x i = false).card = a).card = n.choose a := by
  classical
  have he : (Finset.powersetCard a (Finset.univ : Finset (Fin n))).card = n.choose a := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← he]
  refine Finset.card_bij (fun x _ ↦ Finset.univ.filter fun i ↦ x i = false) ?_ ?_ ?_
  · intro x hx
    simpa only [Finset.mem_powersetCard_univ] using (Finset.mem_filter.mp hx).2
  · intro x _ y _ hxy
    funext i
    have h := Finset.ext_iff.mp hxy i
    simp only [Finset.mem_filter_univ] at h
    cases hi : x i <;> cases hj : y i <;> simp_all
  · intro s hs
    refine ⟨fun i ↦ decide (i ∉ s), ?_, ?_⟩
    · have hfilter : (Finset.univ.filter fun i ↦ decide (i ∉ s) = false) = s := by
        ext i
        simp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfilter]; exact Finset.mem_powersetCard_univ.mp hs⟩
    · ext i
      simp

/-- At the top level the character is constant on the middle slice. -/
private lemma majority_fourierCoeff_top (m : ℕ) :
    fourierCoeff (majority m) Finset.univ =
      (-1 : ℝ) ^ m * ((2 * m).choose m / (2 : ℝ) ^ (2 * m)) := by
  classical
  have hu : (Finset.univ : Finset (Fin (2 * m))).image Fin.castSucc ∪ {Fin.last (2 * m)}
      = Finset.univ := by
    ext i
    obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i <;> simp
  rw [← hu, ← Hypercontractivity.fourierCoeff_diffLast, fourierCoeff_eq]
  have h (x : BoolCube (2 * m)) :
      Hypercontractivity.diffLast (majority m) x * chiS Finset.univ x =
        if (Finset.univ.filter fun i ↦ x i = false).card = m then (-1 : ℝ) ^ m else 0 := by
    rw [majority_diffLast]
    split_ifs with hx
    · rw [one_mul, chiS_univ_eq_pow_card_true, card_true_of_card_false hx]
    · rw [zero_mul]
  simp_rw [h]
  rw [← Finset.sum_filter, Finset.sum_const, card_cube_slice, nsmul_eq_mul]
  rw [uniformWeight_eq_inv_pow, inv_pow, div_eq_mul_inv]
  ring

private lemma choose_succ_cast (n k : ℕ) (hk : k ≤ n) :
    ((n + 1).choose k : ℝ) = (n.choose k : ℝ) * (n + 1) / (n + 1 - k) := by
  have hd : (0 : ℝ) < n + 1 - k := by
    have h : (k : ℝ) ≤ n := by exact_mod_cast hk
    linarith
  rw [eq_div_iff hd.ne']
  have hsub : ((n + 1 - k : ℕ) : ℝ) = n + 1 - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [← hsub]
  exact_mod_cast (Nat.choose_mul_succ_eq n k).symm

private lemma central_choose_succ_cast (m : ℕ) :
    ((2 * m + 2).choose (m + 1) : ℝ) = 2 * ((2 * m).choose m : ℝ) * (2 * m + 1) / (m + 1) := by
  rw [eq_div_iff (by positivity)]
  exact MajoritySpectrum.central_choose_succ_mul_cast m

/-- The exact binomial expression obeys the same dimension recurrence as the coefficient. -/
private lemma majority_choose_factor_succ (m p : ℕ) (hp : p ≤ m) :
    ((m + 1).choose p : ℝ) / (2 * (m + 1)).choose (2 * p) *
        ((2 * (m + 1)).choose (m + 1) / (2 : ℝ) ^ (2 * (m + 1))) =
      (1 - (2 * p + 1 : ℝ) / (2 * (m + 1))) *
        ((m.choose p : ℝ) / (2 * m).choose (2 * p) * ((2 * m).choose m / (2 : ℝ) ^ (2 * m))) := by
  rw [show 2 * (m + 1) = 2 * m + 2 by ring, central_choose_succ_cast,
    show 2 * m + 2 = (2 * m + 1) + 1 by ring,
    choose_succ_cast (2 * m + 1) (2 * p) (by omega),
    choose_succ_cast (2 * m) (2 * p) (by omega),
    choose_succ_cast m p hp]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_add, pow_one]
  have hc : (0 : ℝ) < (2 * m).choose (2 * p) := by
    exact_mod_cast Nat.choose_pos (show 2 * p ≤ 2 * m by omega)
  have hp' : (p : ℝ) ≤ m := by exact_mod_cast hp
  have hm' : (0 : ℝ) ≤ m := by positivity
  have hd : (1 : ℝ) + ((m : ℝ) - p) ≠ 0 := by linarith
  have hd' : (m : ℝ) + 1 - p ≠ 0 := by linarith
  field_simp [hd, hd']
  ring

/-- At cardinality `2p + 1`, the majority Fourier coefficient is `(-1)^p` times
the proportion of the middle slice, scaled by `C(m,p) / C(2m,2p)`. [OD14, Thm. 5.19]

**Proof sketch.** At the top level, the last-coordinate half-difference is the middle-slice
indicator and the remaining full character has constant sign there. For a lower level,
permute the subset to use old coordinates. Adding two coordinates multiplies the
coefficient and the binomial expression by the same factor. -/
lemma majority_fourierCoeff_card_odd (m : ℕ) (S : Finset (Fin (2 * m + 1))) (p : ℕ)
    (hS : S.card = 2 * p + 1) :
    fourierCoeff (majority m) S = (-1 : ℝ) ^ p *
      (m.choose p / (2 * m).choose (2 * p) : ℝ) *
      ((2 * m).choose m / (2 : ℝ) ^ (2 * m)) := by
  induction m with
  | zero =>
    have hc : S.card ≤ 2 * 0 + 1 := by simpa using Finset.card_le_univ S
    obtain rfl : p = 0 := by omega
    have hU : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
    rw [hU, majority_fourierCoeff_top]
    simp
  | succ m ih =>
    have hc : S.card ≤ 2 * (m + 1) + 1 := by simpa using Finset.card_le_univ S
    rcases eq_or_lt_of_le (show p ≤ m + 1 by omega) with rfl | hp
    · have hU : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
      rw [hU, majority_fourierCoeff_top]
      simp
    · obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin (2 * m + 1)))) (n := 2 * p + 1)
        (by simpa using (show 2 * p + 1 ≤ 2 * m + 1 by omega))
      rw [majority_fourierCoeff_eq_of_card_eq (m + 1) S (T.image (majorityOldEmbedding m))
          (by rw [Finset.card_image_of_injective _ (majorityOldEmbedding_injective m), hS, hT]),
        majority_fourierCoeff_old_subset, hT, ih T hT]
      conv_rhs => rw [mul_assoc, majority_choose_factor_succ m p (by omega)]
      push_cast
      ring

end BooleanAnalysis.ThresholdFunctions
