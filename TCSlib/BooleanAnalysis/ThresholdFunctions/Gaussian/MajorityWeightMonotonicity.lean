/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MajorityFourierRecurrence
import TCSlib.BooleanAnalysis.ThresholdFunctions.Majority

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Monotonicity of majority noise stability

## Main definitions

This module introduces no new definitions.

## Main results

Adding two majority coordinates decreases every level already present in the
smaller cube. Parseval and summation by parts then imply noise stability
monotonicity for nonnegative correlations. The proof uses the elementary
projection recurrence, without an exact formula for majority coefficients.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §5.3 and Corollary 5.21.
-/

open scoped BigOperators
namespace BooleanAnalysis.ThresholdFunctions

private lemma weightLevel_eq_sum {n : ℕ} (f : BooleanFunc n) (d : ℕ) :
    weightLevel d f = ∑ S, if S.card = d then fourierCoeff f S ^ 2 else 0 := rfl

/-- A symmetric majority level is its number of subsets times any coefficient squared.

**Proof sketch.** Coefficients agree on equal-sized subsets, and `powersetCard`
counts these subsets by a binomial coefficient. -/
lemma majority_weightLevel_eq_choose_mul_sq (m : ℕ) (S : Finset (Fin (2 * m + 1))) :
    weightLevel S.card (majority m) =
      (Nat.choose (2 * m + 1) S.card : ℝ) * fourierCoeff (majority m) S ^ 2 := by
  classical
  have hfilter : (Finset.univ.filter fun T : Finset (Fin (2 * m + 1)) ↦ T.card = S.card) =
      Finset.powersetCard S.card Finset.univ := by ext T; simp
  have hcount : (Finset.univ.filter fun T : Finset (Fin (2 * m + 1)) ↦ T.card = S.card).card =
      Nat.choose (2 * m + 1) S.card := by
    rw [hfilter, Finset.card_powersetCard]
    simp
  rw [weightLevel_eq_sum, ← Finset.sum_filter,
    Finset.sum_congr rfl (fun T hT ↦ congrArg (fun c : ℝ ↦ c ^ 2)
      (majority_fourierCoeff_eq_of_card_eq m T S (Finset.mem_filter.mp hT).2)),
    Finset.sum_const, hcount, nsmul_eq_mul]

/-- The binomial multiplicity increase is dominated by the squared projection multiplier.

**Proof sketch.** Apply the binomial recurrence twice and cancel the positive
factors. The remaining inequality is the nonnegativity of the degree. -/
lemma choose_mul_projection_sq_le {n d : ℕ} (hd : d ≤ n) :
    (Nat.choose (n + 2) d : ℝ) * (1 - (d : ℝ) / (n + 1 : ℝ)) ^ 2 ≤
      (Nat.choose n d : ℝ) := by
  have e1 := Nat.choose_mul_succ_eq n d
  have e2 := Nat.choose_mul_succ_eq (n + 1) d
  have hd1 : d ≤ n + 1 := by omega
  have hd2 : d ≤ n + 1 + 1 := by omega
  have he1 : (Nat.choose n d : ℝ) * (n + 1 : ℝ) =
      (Nat.choose (n + 1) d : ℝ) * (n + 1 - d : ℝ) := by
    exact_mod_cast e1
  have he2 : (Nat.choose (n + 1) d : ℝ) * (n + 2 : ℝ) =
      (Nat.choose (n + 2) d : ℝ) * (n + 2 - d : ℝ) := by
    have h : (n + 1 + 1 - d : ℕ) = n + 2 - d := by omega
    simpa only [Nat.cast_mul, Nat.cast_sub hd2, Nat.cast_add, Nat.cast_one,
      show (n + 1 + 1 : ℕ) = n + 2 by omega] using congrArg (fun t : ℕ ↦ (t : ℝ)) e2
  have hn : 0 < (n + 1 : ℝ) := by positivity
  have ht : 0 < (n + 2 - d : ℝ) := by
    have h : (d : ℝ) ≤ n := by exact_mod_cast hd
    linarith
  have hu : 0 ≤ (n + 1 - d : ℝ) := by
    have h : (d : ℝ) ≤ n := by exact_mod_cast hd
    linarith
  have hid : (Nat.choose (n + 2) d : ℝ) * (n + 2 - d) * (n + 1 - d) =
      (Nat.choose n d : ℝ) * (n + 2) * (n + 1) := by
    calc
      _ = ((Nat.choose (n + 1) d : ℝ) * (n + 2)) * (n + 1 - d) := by rw [← he2]
      _ = ((Nat.choose n d : ℝ) * (n + 1)) * (n + 2) := by nlinarith [he1]
      _ = _ := by ring
  have hratio : (n + 2 : ℝ) * (n + 1 - d) ≤ (n + 1) * (n + 2 - d) := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have hb : (Nat.choose (n + 2) d : ℝ) * (n + 1 - d) ^ 2 ≤
      (n + 1 : ℝ) ^ 2 * Nat.choose n d := by
    apply (mul_le_mul_iff_left₀ ht).mp
    calc
      _ = ((Nat.choose (n + 2) d : ℝ) * (n + 2 - d) * (n + 1 - d)) * (n + 1 - d) := by ring
      _ = ((Nat.choose n d : ℝ) * (n + 2) * (n + 1)) * (n + 1 - d) := by rw [hid]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hratio
          (mul_nonneg (Nat.cast_nonneg (Nat.choose n d)) hn.le)
        nlinarith [h]
  have he : (1 - (d : ℝ) / (n + 1 : ℝ)) ^ 2 =
      (n + 1 - d : ℝ) ^ 2 / (n + 1 : ℝ) ^ 2 := by field_simp
  rw [he, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hn)]
  nlinarith [hb]

/-- Every previously present Fourier level loses weight when two majority inputs are added.

**Proof sketch.** Use the projection coefficient recurrence, count subsets in each
level, and bound the resulting binomial multiplier. [OD14, Corollary 5.21] -/
lemma majority_weightLevel_le_direct (m d : ℕ) (hd : d ≤ 2 * m + 1) :
    weightLevel d (majority (m + 1)) ≤ weightLevel d (majority m) := by
  classical
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (2 * m + 1)))) (by simpa using hd)
  have hT : (S.image (majorityOldEmbedding m)).card = S.card :=
    Finset.card_image_of_injective S (majorityOldEmbedding_injective m)
  have hnew := majority_weightLevel_eq_choose_mul_sq (m + 1)
    (S.image (majorityOldEmbedding m))
  rw [hT, majority_fourierCoeff_old_subset, hS] at hnew
  have hold := majority_weightLevel_eq_choose_mul_sq m S
  rw [hS] at hold
  rw [hnew, hold, mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  convert choose_mul_projection_sq_le hd using 1
  congr 2
  push_cast
  ring

/-- Majority prefixes decrease when two coordinates are added.

**Proof sketch.** Compare each old level separately. Beyond the old dimension,
Parseval and nonnegative weights bound the new prefix by the old total mass one. -/
lemma majority_prefix_weight_le_direct (m : ℕ) :
    ∀ j, j ≤ 2 * (m + 1) + 2 →
      ∑ k ∈ Finset.range j, weightLevel k (majority (m + 1))
        ≤ ∑ k ∈ Finset.range j, weightLevel k (majority m) := by
  intro j hj
  have hterm : ∀ k, k ≤ 2 * m + 1 →
      weightLevel k (majority (m + 1)) ≤ weightLevel k (majority m) :=
    majority_weightLevel_le_direct m
  rcases le_or_gt j (2 * m + 2) with hjle | hjgt
  · refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact hterm k (by omega)
  · -- beyond level `2m+1` the smaller majority has no weight left, so its prefix is already `1`
    have ha : ∑ k ∈ Finset.range j, weightLevel k (majority m) = 1 := by
      have hsub : Finset.range (2 * m + 1 + 1) ⊆ Finset.range j :=
        GCongr.finset_range_subset_of_le (show 2 * m + 1 + 1 ≤ j by omega)
      have hzero : ∀ k ∈ Finset.range j, k ∉ Finset.range (2 * m + 1 + 1) →
          weightLevel k (majority m) = 0 := by
        intro k _ hk
        rw [Finset.mem_range] at hk
        exact weightLevel_eq_zero_of_lt (by omega) _
      rw [← Finset.sum_subset hsub hzero]
      exact sum_weightLevel_eq_one (majority_isPmOne m)
    have hb : ∑ k ∈ Finset.range j, weightLevel k (majority (m + 1)) ≤ 1 := by
      have hsub : Finset.range j ⊆ Finset.range (2 * (m + 1) + 1 + 1) :=
        GCongr.finset_range_subset_of_le (show j ≤ 2 * (m + 1) + 1 + 1 by omega)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ ↦ weightLevel_nonneg k (majority (m + 1)))
      rwa [sum_weightLevel_eq_one (majority_isPmOne (m + 1))] at hle
    rw [ha]
    exact hb

/-- At nonnegative correlation the noise stability of majority decreases as two variables are
added. [OD14, Cor. 5.21]

**Proof sketch.** Pad both Fourier level sequences to the larger dimension and
apply finite summation by parts to their prefix comparison and equal total mass. -/
theorem majority_noiseStability_antitone_direct {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (m : ℕ) :
    noiseStability ρ (majority (m + 1)) ≤ noiseStability ρ (majority m) := by
  have hNa : ∀ g : ℕ → ℝ, ∑ k ∈ Finset.range (2 * m + 1 + 1), g k * weightLevel k (majority m)
      = ∑ k ∈ Finset.range (2 * (m + 1) + 2), g k * weightLevel k (majority m) := by
    intro g
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k _ hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [weightLevel_eq_zero_of_lt (by omega) (majority m), mul_zero]
  have hstaba : noiseStability ρ (majority m)
      = ∑ k ∈ Finset.range (2 * (m + 1) + 2), ρ ^ k * weightLevel k (majority m) := by
    rw [noiseStability_eq_sum_weightLevel]
    exact hNa (fun k ↦ ρ ^ k)
  have hstabb : noiseStability ρ (majority (m + 1))
      = ∑ k ∈ Finset.range (2 * (m + 1) + 2), ρ ^ k * weightLevel k (majority (m + 1)) := by
    rw [noiseStability_eq_sum_weightLevel]
  have htot : ∑ k ∈ Finset.range (2 * (m + 1) + 2), weightLevel k (majority (m + 1))
      = ∑ k ∈ Finset.range (2 * (m + 1) + 2), weightLevel k (majority m) := by
    rw [sum_weightLevel_eq_one (majority_isPmOne (m + 1))]
    have h := hNa (fun _ ↦ (1 : ℝ))
    simp only [one_mul] at h
    rw [← h, sum_weightLevel_eq_one (majority_isPmOne m)]
  rw [hstaba, hstabb]
  exact sum_pow_mul_le_of_prefix_le hρ0 hρ1 _ _ (majority_prefix_weight_le_direct m) htot

end BooleanAnalysis.ThresholdFunctions
