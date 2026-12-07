/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import TCSlib.BooleanAnalysis.ThresholdFunctions.Basic
import TCSlib.BooleanAnalysis.ThresholdFunctions.Majority.LimitTail
import TCSlib.BooleanAnalysis.ThresholdFunctions.Majority.Coefficient

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Fourier coefficients of majority

This file states the exact and asymptotic formulas for the Fourier spectrum of the odd-arity
majority function.

## Main definitions

* `majorityLimitWeight`: the limiting Fourier weight on a fixed level.

## Main results

* `majority_fourierCoeff_even` and `majority_fourierCoeff_odd` give the exact coefficients.
* `majority_fourierCoeff_duality` relates complementary odd levels.
* `majority_weight_strictAnti`: each fixed odd level decreases with dimension.
* `majority_noiseStability_antitone`: at nonnegative correlation the noise stability of majority
  decreases with dimension.
* `majority_weight_tendsto` identifies the limiting level weights.
* `majority_weight_asymptotics` records the fixed-level and tail asymptotics.

## Contents

* `Majority.Coefficient` proves the exact formula by the dimension recurrence.
* `Majority.CentralBinomial` supplies the Wallis bounds.
* `Majority.LimitTail` estimates the limiting weights and their tail.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014;
  arXiv edition, 2021, §5.3.
* [Tit62] R. C. Titsworth, Correlation properties of cyclic sequences, 1962.
* [Kal02] G. Kalai, A Fourier-theoretic perspective on the Condorcet paradox, 2002.
-/

open Filter
open scoped BigOperators Topology

namespace BooleanAnalysis
namespace ThresholdFunctions

open MajoritySpectrum

/-! ## Elementary properties of majority -/

/-- Majority is `±1`-valued. -/
lemma majority_isPmOne (m : ℕ) : isPmOne (majority m) := by
  intro x
  by_cases h : (Finset.univ.filter fun i ↦ x i = false).card > m
  · exact Or.inl (by simp [majority, h])
  · exact Or.inr (by simp [majority, h])

/-- Majority of odd arity is an odd function: negating every input bit negates the output. -/
lemma majority_isOddFunc (m : ℕ) : isOddFunc (majority m) := by
  classical
  intro x
  have hcompl : (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ (!x i) = false).card
      = 2 * m + 1 - (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ x i = false).card := by
    have hsplit : (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ (!x i) = false)
        = Finset.univ \ Finset.univ.filter fun i : Fin (2 * m + 1) ↦ x i = false := by
      ext i
      simp
    rw [hsplit, Finset.card_sdiff]
    simp
  have hle : (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ x i = false).card ≤ 2 * m + 1 := by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin (2 * m + 1)))
      (fun i ↦ x i = false)
    simpa using h
  simp only [majority, hcompl]
  by_cases h : (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ x i = false).card > m
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]
    norm_num

/-! ## Level weights and noise stability -/

/-- Fourier level weights are nonnegative. -/
lemma weightLevel_nonneg {n : ℕ} (k : ℕ) (f : BooleanFunc n) : 0 ≤ weightLevel k f := by
  refine Finset.sum_nonneg fun S _ ↦ ?_
  split
  · positivity
  · exact le_rfl

/-- There is no Fourier weight above the number of variables. -/
lemma weightLevel_eq_zero_of_lt {n k : ℕ} (hk : n < k) (f : BooleanFunc n) :
    weightLevel k f = 0 := by
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  have hS : S.card ≤ n := by simpa using Finset.card_le_univ S
  exact if_neg (by omega)

/-- Grouping the Fourier expansion by levels: any weighting depending only on the cardinality of a
set can be summed level by level. -/
lemma sum_fourier_sq_eq_sum_weightLevel {n : ℕ} (g : ℕ → ℝ) (f : BooleanFunc n) :
    ∑ S : Finset (Fin n), g S.card * fourierCoeff f S ^ 2
      = ∑ k ∈ Finset.range (n + 1), g k * weightLevel k f := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1))
      (g := fun S : Finset (Fin n) ↦ S.card)
      (fun S _ ↦ by
        have hS : S.card ≤ n := by simpa using Finset.card_le_univ S
        simp only [Finset.mem_range]
        omega)
      (fun S ↦ g S.card * fourierCoeff f S ^ 2)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [weightLevel, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S.card = k <;> simp [hS]

/-- Noise stability as the generating function of the Fourier level weights. -/
lemma noiseStability_eq_sum_weightLevel {n : ℕ} (ρ : ℝ) (f : BooleanFunc n) :
    noiseStability ρ f = ∑ k ∈ Finset.range (n + 1), ρ ^ k * weightLevel k f := by
  rw [noiseStability, stability_formula]
  exact sum_fourier_sq_eq_sum_weightLevel (fun k ↦ ρ ^ k) f

/-- Parseval, level by level. -/
lemma sum_weightLevel_eq_one {n : ℕ} {f : BooleanFunc n} (hf : isPmOne f) :
    ∑ k ∈ Finset.range (n + 1), weightLevel k f = 1 := by
  have h := sum_fourier_sq_eq_sum_weightLevel (fun _ ↦ (1 : ℝ)) f
  simp only [one_mul] at h
  rw [← h, parseval_pm_one f hf]

/-- Summation by parts: if the partial sums of `b` never exceed those of `a`, the two sequences
have the same total mass, and the weights `ρ ^ k` are nonincreasing, then `b` has the smaller
generating-function value.

**Proof sketch.** Abel summation writes the difference as nonnegative prefix differences
weighted by successive drops in the geometric sequence. The total-mass term vanishes. -/
lemma sum_pow_mul_le_of_prefix_le {N : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (a b : ℕ → ℝ)
    (hpre : ∀ j, j ≤ N → ∑ k ∈ Finset.range j, b k ≤ ∑ k ∈ Finset.range j, a k)
    (htot : ∑ k ∈ Finset.range N, b k = ∑ k ∈ Finset.range N, a k) :
    ∑ k ∈ Finset.range N, ρ ^ k * b k ≤ ∑ k ∈ Finset.range N, ρ ^ k * a k := by
  set d : ℕ → ℝ := fun k ↦ a k - b k with hd
  have hD (j : ℕ) (hj : j ≤ N) : 0 ≤ ∑ k ∈ Finset.range j, d k := by
    simp only [hd, Finset.sum_sub_distrib]
    linarith [hpre j hj]
  have hDN : ∑ k ∈ Finset.range N, d k = 0 := by
    simp only [hd, Finset.sum_sub_distrib, htot, sub_self]
  -- Abel summation against the nonincreasing weights `ρ ^ k`.
  have key : ∑ k ∈ Finset.range N, ρ ^ k * d k
      = ∑ i ∈ Finset.range (N - 1), (ρ ^ i - ρ ^ (i + 1)) * ∑ k ∈ Finset.range (i + 1), d k := by
    have h := Finset.sum_range_by_parts (fun k : ℕ ↦ ρ ^ k) d N
    simp only [smul_eq_mul] at h
    rw [h, hDN, mul_zero, zero_sub, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range N, ρ ^ k * d k := by
    rw [key]
    refine Finset.sum_nonneg fun i hi ↦ mul_nonneg ?_ (hD (i + 1) ?_)
    · rw [sub_nonneg, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hρ0 i) hρ1
    · rw [Finset.mem_range] at hi
      omega
  simp only [hd, mul_sub, Finset.sum_sub_distrib] at hnonneg
  linarith

/-! ## Exact Fourier coefficients -/

/-- Every even-degree Fourier coefficient of odd-arity majority vanishes.
[OD14, Thm. 5.19]

**Proof sketch.** Majority is odd under simultaneous negation of all input bits. Pairing each input
with its negation shows that an even Walsh character has zero correlation with majority. -/
theorem majority_fourierCoeff_even (m : ℕ) (S : Finset (Fin (2 * m + 1)))
    (hS : Even S.card) :
    fourierCoeff (majority m) S = 0 :=
  fourierCoeff_odd_even _ (majority_isOddFunc m) S hS

/-- For an odd set `S`, the Fourier coefficient of majority has the stated binomial formula.
[OD14, Thm. 5.19; Tit62]

**Proof sketch.** At the top level the last-coordinate half-difference detects the middle
Hamming slice, where the remaining full character is constant. At lower levels, adding two
coordinates multiplies the coefficient and the binomial formula by the same factor. -/
theorem majority_fourierCoeff_odd (m : ℕ) (S : Finset (Fin (2 * m + 1)))
    (hS : Odd S.card) :
    fourierCoeff (majority m) S =
      (-1 : ℝ) ^ ((S.card - 1) / 2) *
        (Nat.choose m ((S.card - 1) / 2) / Nat.choose (2 * m) (S.card - 1) : ℝ) *
          (Nat.choose (2 * m) m / 2 ^ (2 * m) : ℝ) := (by
  obtain ⟨p, hp⟩ := hS
  rw [hp, show (2 * p + 1 - 1) / 2 = p by omega, show 2 * p + 1 - 1 = 2 * p by omega]
  exact majority_fourierCoeff_card_odd m S p hp
)

/-- The common magnitude `C(m, p) / C(2m, 2p)` of the level-`(2p+1)` majority coefficients is
invariant under `p ↦ m - p`. -/
private lemma choose_div_choose_symm {m p q : ℕ} (hpq : p + q = m) :
    (Nat.choose m q / Nat.choose (2 * m) (2 * q) : ℝ) =
      Nat.choose m p / Nat.choose (2 * m) (2 * p) := by
  obtain rfl : q = m - p := by omega
  rw [Nat.choose_symm (by omega), show 2 * (m - p) = 2 * m - 2 * p by omega,
    Nat.choose_symm (by omega)]

/-- Fourier coefficients on complementary odd levels of majority agree up to the sign
`(-1)^m`. [OD14, Cor. 5.20]

**Proof sketch.** Substitute the exact formula from `majority_fourierCoeff_odd` for both sets and
use binomial symmetry after the cardinalities are seen to add to `2m+2`. -/
theorem majority_fourierCoeff_duality (m : ℕ)
    (S T : Finset (Fin (2 * m + 1))) (hcard : S.card + T.card = 2 * m + 2) :
    fourierCoeff (majority m) S = (-1 : ℝ) ^ m * fourierCoeff (majority m) T := by
  have hSle : S.card ≤ 2 * m + 1 := by simpa using Finset.card_le_univ S
  rcases Nat.even_or_odd S.card with hS | ⟨p, hp⟩
  · have hT : Even T.card := by
      obtain ⟨r, hr⟩ := hS
      exact ⟨m + 1 - r, by omega⟩
    rw [majority_fourierCoeff_even m S hS, majority_fourierCoeff_even m T hT, mul_zero]
  · obtain ⟨q, hq, hpq⟩ : ∃ q, T.card = 2 * q + 1 ∧ p + q = m := ⟨m - p, by omega, by omega⟩
    rw [majority_fourierCoeff_odd m S ⟨p, hp⟩, majority_fourierCoeff_odd m T ⟨q, hq⟩, hp, hq,
      show (2 * p + 1 - 1) / 2 = p by omega, show 2 * p + 1 - 1 = 2 * p by omega,
      show (2 * q + 1 - 1) / 2 = q by omega, show 2 * q + 1 - 1 = 2 * q by omega,
      choose_div_choose_symm hpq, ← hpq, pow_add]
    have hsq : (-1 : ℝ) ^ q * (-1) ^ q = 1 := by rw [← pow_add]; exact Even.neg_one_pow ⟨q, rfl⟩
    linear_combination (-((-1 : ℝ) ^ p * (Nat.choose (p + q) p / Nat.choose (2 * (p + q)) (2 * p))
      * (Nat.choose (2 * (p + q)) (p + q) / 2 ^ (2 * (p + q))))) * hsq

/-- Every even Fourier level of odd-arity majority carries no weight. -/
lemma majority_weightLevel_even (m k : ℕ) (hk : Even k) : weightLevel k (majority m) = 0 := by
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  by_cases hS : S.card = k
  · rw [if_pos hS, majority_fourierCoeff_even m S (hS ▸ hk)]
    norm_num
  · exact if_neg hS

/-- On an odd level all Fourier coefficients of majority share the same absolute value, so the
level weight is the number of sets of that size times the square of the common value.

**Proof sketch.** Squares erase the sign in the coefficient formula. Count the remaining
terms by the cardinality of the fixed-size powerset. -/
lemma majority_weightLevel_odd (m k : ℕ) (hk : Odd k) :
    weightLevel k (majority m)
      = (Nat.choose (2 * m + 1) k : ℝ) *
        ((Nat.choose m ((k - 1) / 2) / Nat.choose (2 * m) (k - 1) : ℝ) *
          (Nat.choose (2 * m) m / 2 ^ (2 * m) : ℝ)) ^ 2 := by
  classical
  have hfilter : (Finset.univ.filter fun S : Finset (Fin (2 * m + 1)) ↦ S.card = k)
      = Finset.powersetCard k Finset.univ := by
    ext S
    simp
  have hcount : (Finset.univ.filter fun S : Finset (Fin (2 * m + 1)) ↦ S.card = k).card
      = Nat.choose (2 * m + 1) k := by
    rw [hfilter, Finset.card_powersetCard]
    simp
  have hsign : (((-1 : ℝ)) ^ ((k - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    exact Even.neg_one_pow ⟨(k - 1) / 2, by ring⟩
  have hterm : ∀ S : Finset (Fin (2 * m + 1)), S.card = k →
      fourierCoeff (majority m) S ^ 2
        = ((Nat.choose m ((k - 1) / 2) / Nat.choose (2 * m) (k - 1) : ℝ) *
            (Nat.choose (2 * m) m / 2 ^ (2 * m) : ℝ)) ^ 2 := by
    intro S hS
    rw [majority_fourierCoeff_odd m S (hS ▸ hk), hS]
    calc ((-1 : ℝ) ^ ((k - 1) / 2)
            * (Nat.choose m ((k - 1) / 2) / Nat.choose (2 * m) (k - 1) : ℝ)
            * (Nat.choose (2 * m) m / 2 ^ (2 * m) : ℝ)) ^ 2
        = (((-1 : ℝ)) ^ ((k - 1) / 2)) ^ 2 *
            ((Nat.choose m ((k - 1) / 2) / Nat.choose (2 * m) (k - 1) : ℝ)
              * (Nat.choose (2 * m) m / 2 ^ (2 * m) : ℝ)) ^ 2 := by ring
      _ = _ := by rw [hsign, one_mul]
  rw [weightLevel, ← Finset.sum_filter,
    Finset.sum_congr rfl fun S hS ↦ hterm S (Finset.mem_filter.mp hS).2,
    Finset.sum_const, hcount, nsmul_eq_mul]

/-- Complementary Fourier levels of majority are related by the corresponding binomial ratio.
[OD14, Cor. 5.20]

**Proof sketch.** All coefficients on a given odd level have the same absolute value, so each level weight
is a binomial count times that common square; the two counts differ exactly by the factor
`k / (2m + 2 - k)`. -/
theorem majority_weight_duality (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    weightLevel (2 * m + 2 - k) (majority m) =
      (k : ℝ) / (2 * m + 2 - k) * weightLevel k (majority m) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [weightLevel_eq_zero_of_lt (by omega) (majority m)]
    simp
  rcases Nat.even_or_odd k with hke | ⟨p, rfl⟩
  · have h1 : Even (2 * m + 2 - k) := by
      obtain ⟨r, hr⟩ := hke
      exact ⟨m + 1 - r, by omega⟩
    rw [majority_weightLevel_even m _ h1, majority_weightLevel_even m k hke]
    ring
  obtain ⟨q, hq, hpq⟩ : ∃ q, 2 * m + 2 - (2 * p + 1) = 2 * q + 1 ∧ p + q = m :=
    ⟨m - p, by omega, by omega⟩
  -- The two levels have binomial counts in the ratio `k : (2m + 2 - k)`.
  have hcount : ((2 * q + 1 : ℕ) : ℝ) * Nat.choose (2 * m + 1) (2 * q + 1)
      = ((2 * p + 1 : ℕ) : ℝ) * Nat.choose (2 * m + 1) (2 * p + 1) := by
    have h := Nat.choose_succ_right_eq (2 * m + 1) (2 * p)
    rw [show 2 * m + 1 - 2 * p = 2 * q + 1 by omega,
      ← Nat.choose_symm (show 2 * p ≤ 2 * m + 1 by omega),
      show 2 * m + 1 - 2 * p = 2 * q + 1 by omega] at h
    rw [mul_comm, mul_comm ((2 * p + 1 : ℕ) : ℝ)]
    exact_mod_cast h.symm
  have hden : (2 : ℝ) * m + 2 - (2 * p + 1 : ℕ) = (2 * q + 1 : ℕ) := by
    push_cast; rw [← hpq]; push_cast; ring
  rw [hq, majority_weightLevel_odd m _ ⟨q, rfl⟩, majority_weightLevel_odd m _ ⟨p, rfl⟩,
    show (2 * p + 1 - 1) / 2 = p by omega, show 2 * p + 1 - 1 = 2 * p by omega,
    show (2 * q + 1 - 1) / 2 = q by omega, show 2 * q + 1 - 1 = 2 * q by omega,
    choose_div_choose_symm hpq, hden]
  conv_rhs => rw [div_mul_eq_mul_div]
  rw [eq_div_iff (by positivity)]
  linear_combination (((Nat.choose m p / Nat.choose (2 * m) (2 * p) : ℝ)
      * (Nat.choose (2 * m) m / 2 ^ (2 * m) : ℝ)) ^ 2) * hcount

/-! ## Monotonicity and asymptotics -/

/-- Two steps of the binomial recurrence `C(n, k) (n + 1) = C(n + 1, k) (n + 1 - k)`, written
without truncated subtraction: if `N = k + a`, then
`C(N + 2, k) (a + 2)(a + 1) = C(N, k) (N + 2)(N + 1)`. -/
private lemma choose_add_two_mul {N k a : ℕ} (h : N = k + a) :
    (N + 2).choose k * ((a + 2) * (a + 1)) = N.choose k * ((N + 2) * (N + 1)) := by
  subst h
  have e1 := Nat.choose_mul_succ_eq (k + a) k
  have e2 := Nat.choose_mul_succ_eq (k + a + 1) k
  rw [show k + a + 1 - k = a + 1 by omega] at e1
  rw [show k + a + 1 + 1 - k = a + 2 by omega] at e2
  calc (k + a + 2).choose k * ((a + 2) * (a + 1))
      = (k + a + 1 + 1).choose k * (a + 2) * (a + 1) := by ring
    _ = (k + a + 1).choose k * (a + 1) * (k + a + 2) := by rw [← e2]; ring
    _ = (k + a).choose k * ((k + a + 2) * (k + a + 1)) := by rw [← e1]; ring

/-- For every fixed odd level present in the smaller cube, majority's level weight strictly
decreases when two variables are added. [OD14, Cor. 5.21]

**Proof sketch.** Insert the exact binomial expression for the level weight and simplify the ratio
between consecutive odd dimensions. Every remaining factor is strictly less than one. -/
theorem majority_weight_strictAnti (m k : ℕ) (hkodd : Odd k) (hk : k ≤ 2 * m + 1) :
    weightLevel k (majority (m + 1)) < weightLevel k (majority m) := by
  obtain ⟨p, rfl⟩ := hkodd
  obtain ⟨w, rfl⟩ : ∃ w, m = p + w := ⟨m - p, by omega⟩
  -- The four binomial recurrences relating the two dimensions, cast to `ℝ`.
  have I1 : ((2 * (p + w) + 3).choose (2 * p + 1) : ℝ) * ((2 * w + 2) * (2 * w + 1)) =
      (2 * (p + w) + 1).choose (2 * p + 1) * ((2 * (p + w) + 3) * (2 * (p + w) + 2)) := by
    exact_mod_cast choose_add_two_mul (N := 2 * (p + w) + 1) (a := 2 * w) (by ring)
  have I2 : ((p + w).choose p : ℝ) * ((p + w) + 1) = (p + w + 1).choose p * (w + 1) := by
    have h := Nat.choose_mul_succ_eq (p + w) p
    rw [show p + w + 1 - p = w + 1 by omega] at h
    exact_mod_cast h
  have I3 : ((2 * (p + w) + 2).choose (2 * p) : ℝ) * ((2 * w + 2) * (2 * w + 1)) =
      (2 * (p + w)).choose (2 * p) * ((2 * (p + w) + 2) * (2 * (p + w) + 1)) := by
    exact_mod_cast choose_add_two_mul (N := 2 * (p + w)) (a := 2 * w) (by ring)
  have I4 : ((2 * (p + w) + 2).choose (p + w + 1) : ℝ) * ((p + w) + 1) =
      2 * (2 * (p + w)).choose (p + w) * (2 * (p + w) + 1) := by
    simpa only [Nat.cast_add] using central_choose_succ_mul_cast (p + w)
  -- Positivity of the binomial coefficients in the smaller dimension.
  have hA : (0 : ℝ) < (2 * (p + w) + 1).choose (2 * p + 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hB : (0 : ℝ) < (p + w).choose p := by exact_mod_cast Nat.choose_pos (by omega)
  have hC : (0 : ℝ) < (2 * (p + w)).choose (2 * p) := by exact_mod_cast Nat.choose_pos (by omega)
  have hD : (0 : ℝ) < (2 * (p + w)).choose (p + w) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [majority_weightLevel_odd (p + w + 1) _ ⟨p, rfl⟩, majority_weightLevel_odd (p + w) _ ⟨p, rfl⟩,
    show (2 * p + 1 - 1) / 2 = p by omega, show 2 * p + 1 - 1 = 2 * p by omega,
    show 2 * (p + w + 1) + 1 = 2 * (p + w) + 3 by ring,
    show 2 * (p + w + 1) = 2 * (p + w) + 2 by ring]
  generalize ((2 * (p + w) + 3).choose (2 * p + 1) : ℝ) = A₁ at I1 ⊢
  generalize ((2 * (p + w) + 1).choose (2 * p + 1) : ℝ) = A₀ at I1 hA ⊢
  generalize ((p + w + 1).choose p : ℝ) = B₁ at I2 ⊢
  generalize ((p + w).choose p : ℝ) = B₀ at I2 hB ⊢
  generalize ((2 * (p + w) + 2).choose (2 * p) : ℝ) = C₁ at I3 ⊢
  generalize ((2 * (p + w)).choose (2 * p) : ℝ) = C₀ at I3 hC ⊢
  generalize ((2 * (p + w) + 2).choose (p + w + 1) : ℝ) = D₁ at I4 ⊢
  generalize ((2 * (p + w)).choose (p + w) : ℝ) = D₀ at I4 hD ⊢
  -- Solve the recurrences for the binomial coefficients in the larger dimension.
  have hA₁ : A₁ = A₀ * ((2 * (p + w) + 3) * (2 * (p + w) + 2)) / ((2 * w + 2) * (2 * w + 1)) := by
    rw [eq_div_iff (by positivity)]; exact I1
  have hB₁ : B₁ = B₀ * (p + w + 1) / (w + 1) := by
    rw [eq_div_iff (by positivity)]; exact I2.symm
  have hC₁ : C₁ = C₀ * ((2 * (p + w) + 2) * (2 * (p + w) + 1)) / ((2 * w + 2) * (2 * w + 1)) := by
    rw [eq_div_iff (by positivity)]; exact I3
  have hD₁ : D₁ = 2 * D₀ * (2 * (p + w) + 1) / (p + w + 1) := by
    rw [eq_div_iff (by positivity)]; exact I4
  subst hA₁ hB₁ hC₁ hD₁
  -- The ratio of the two level weights is `(2m + 3)(2w + 1) / ((2w + 2)(2m + 2)) < 1`.
  set W₀ := A₀ * (B₀ / C₀ * (D₀ / 2 ^ (2 * (p + w)))) ^ 2 with hW₀def
  have hW₀ : 0 < W₀ := mul_pos hA (pow_pos (mul_pos (div_pos hB hC) (div_pos hD (by positivity))) 2)
  calc _ = W₀ * ((2 * (p + w) + 3) * (2 * w + 1) / ((2 * w + 2) * (2 * (p + w) + 2))) := by
        rw [pow_add, hW₀def]
        field_simp
    _ < W₀ := by
        refine mul_lt_of_lt_one_right hW₀ ((div_lt_one (by positivity)).mpr ?_)
        nlinarith

open scoped Nat

/-- Cancelling factorials yields a balanced binomial identity. -/
private lemma choose_sq_mul_central (p w : ℕ) :
    ((p + w).choose p : ℝ) ^ 2 * (2 * (p + w)).choose (p + w) =
      (2 * (p + w)).choose (2 * p) * (2 * p).choose p * (2 * w).choose w := by
  have choose_eq {n k : ℕ} (hk : k ≤ n) :
      (n.choose k : ℝ) = (n ! : ℝ) / ((k ! : ℝ) * ((n - k)! : ℝ)) := by
    rw [eq_div_iff (by positivity), ← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [choose_eq (show p ≤ p + w by omega),
    choose_eq (show p + w ≤ 2 * (p + w) by omega),
    choose_eq (show 2 * p ≤ 2 * (p + w) by omega),
    choose_eq (show p ≤ 2 * p by omega), choose_eq (show w ≤ 2 * w by omega)]
  simp only [show p + w - p = w by omega, show 2 * (p + w) - (p + w) = p + w by omega,
    show 2 * (p + w) - 2 * p = 2 * w by omega,
    show 2 * p - p = p by omega, show 2 * w - w = w by omega]
  field_simp

/-- The odd level weight factors into three normalized central binomial coefficients.
[OD14, Thm. 5.22 (proof)]

**Proof sketch.** Separate the choice of the last coordinate from the binomial coefficient
counting the level, then cancel factorials and collect the powers of two. -/
private lemma majority_weightLevel_factor (p w : ℕ) :
    weightLevel (2 * p + 1) (majority (p + w)) =
      (2 * ((p + w : ℕ) : ℝ) + 1) / (2 * (p : ℝ) + 1) *
        normalizedCentralBinom p * normalizedCentralBinom w * normalizedCentralBinom (p + w) := by
  have hchoose : ((2 * (p + w) + 1).choose (2 * p + 1) : ℝ) =
      (2 * ((p + w : ℕ) : ℝ) + 1) * (2 * (p + w)).choose (2 * p) / (2 * (p : ℝ) + 1) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (Nat.succ_mul_choose_eq (2 * (p + w)) (2 * p)).symm
  rw [majority_weightLevel_odd _ _ ⟨p, rfl⟩, show 2 * p + 1 - 1 = 2 * p by omega,
    show 2 * p / 2 = p by omega, hchoose, normalizedCentralBinom_eq, normalizedCentralBinom_eq,
    normalizedCentralBinom_eq]
  have hpows : (2 : ℝ) ^ (2 * (p + w)) = 2 ^ (2 * p) * 2 ^ (2 * w) := by
    rw [Nat.mul_add, pow_add]
  rw [hpows]
  have hc : (0 : ℝ) < (2 * (p + w)).choose (2 * p) := by
    exact_mod_cast Nat.choose_pos (show 2 * p ≤ 2 * (p + w) by omega)
  field_simp [hc.ne']
  linear_combination
    ((2 * (p + w)).choose (p + w) : ℝ) * choose_sq_mul_central p w

private lemma tendsto_const_div_odd (a : ℝ) :
    Tendsto (fun m : ℕ ↦ a / (2 * (m : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop <| tendsto_atTop_mono
    (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) tendsto_natCast_atTop_atTop

/-- The finite odd-level weight is its limiting value times the two remaining Wallis factors. -/
private lemma majority_weightLevel_eq_ratio (p w : ℕ) :
    weightLevel (2 * p + 1) (majority (p + w)) = majorityLimitWeight (2 * p + 1) *
      (Real.pi * (2 * ((p + w : ℕ) : ℝ) + 1) / 2 *
        normalizedCentralBinom w * normalizedCentralBinom (p + w)) := by
  rw [majority_weightLevel_factor, majorityLimitWeight_odd]
  field_simp [Real.pi_ne_zero]

/-- The Wallis factor bound transfers to the weight when the level is below the midpoint. -/
private lemma majority_weight_bounds (m k : ℕ) (hk : Odd k) (hm : k ≤ (2 * m + 1) / 2) :
    majorityLimitWeight k ≤ weightLevel k (majority m) ∧
      weightLevel k (majority m) ≤ (1 + 2 * (k : ℝ) / (2 * m + 1)) * majorityLimitWeight k := by
  obtain ⟨p, rfl⟩ := hk
  obtain ⟨w, rfl⟩ : ∃ w, m = p + w := ⟨m - p, by omega⟩
  have hkreal : 2 * (p : ℝ) + 1 ≤ (2 * ((p + w : ℕ) : ℝ) + 1) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    exact_mod_cast (show (2 * p + 1) * 2 ≤ 2 * (p + w) + 1 by omega)
  obtain ⟨hl, hu⟩ := central_ratio_bounds p w hkreal
  have hn : 0 ≤ majorityLimitWeight (2 * p + 1) := by
    rw [majorityLimitWeight_odd]
    exact div_nonneg (mul_nonneg (by positivity) (normalizedCentralBinom_pos p).le)
      (by positivity)
  rw [majority_weightLevel_eq_ratio]
  constructor
  · exact le_mul_of_one_le_right hn hl
  · rw [mul_comm (1 + _)]
    push_cast
    exact mul_le_mul_of_nonneg_left (by push_cast at hu; simpa only [mul_add, mul_one] using hu) hn

/-- Each fixed odd Fourier level of majority converges to the matching coefficient in
`(2/π) * arcsin ρ`, with the chapter's finite-dimensional error bound.
[OD14, Thm. 5.22]

**Proof sketch.** Divide the exact level-weight formula by `majorityLimitWeight k`. The quotient is
a product of two normalized central binomial coefficients times `π n / 2`. Wallis bounds this
ratio between one and `1 + 2k/n` below the midpoint. Squeezing gives convergence for fixed `k`. -/
theorem majority_weight_tendsto (k : ℕ) (hkodd : Odd k) :
    Filter.Tendsto (fun m : ℕ ↦ weightLevel k (majority m)) Filter.atTop
      (nhds (majorityLimitWeight k)) ∧
    ∀ m : ℕ, k ≤ (2 * m + 1) / 2 →
      majorityLimitWeight k ≤ weightLevel k (majority m) ∧
        weightLevel k (majority m) ≤
          (1 + 2 * (k : ℝ) / (2 * m + 1)) * majorityLimitWeight k := (by
  refine ⟨?_, fun m ↦ majority_weight_bounds m k hkodd⟩
  have hbounds : ∀ᶠ m : ℕ in atTop,
      majorityLimitWeight k ≤ weightLevel k (majority m) ∧
        weightLevel k (majority m) ≤ (1 + 2 * (k : ℝ) / (2 * m + 1)) * majorityLimitWeight k := by
    filter_upwards [eventually_ge_atTop k] with m hm
    exact majority_weight_bounds m k hkodd (by omega)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (g := fun _ ↦ majorityLimitWeight k)
    (h := fun m : ℕ ↦ (1 + 2 * (k : ℝ) / (2 * m + 1)) * majorityLimitWeight k)
  · simpa only [add_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_div_odd (2 * k))).mul_const (majorityLimitWeight k)
  · exact hbounds.mono fun _ h ↦ h.1
  · exact hbounds.mono fun _ h ↦ h.2
)

/-- The total Fourier weight of majority on the levels below `j` decreases when two variables are
added.

**Proof sketch.** Compare each level that occurs in the smaller cube. A prefix containing all
of its levels already has weight one by Parseval, which also bounds the larger prefix. -/
lemma majority_prefix_weight_le (m : ℕ) :
    ∀ j, j ≤ 2 * (m + 1) + 2 →
      ∑ k ∈ Finset.range j, weightLevel k (majority (m + 1))
        ≤ ∑ k ∈ Finset.range j, weightLevel k (majority m) := by
  intro j hj
  have hterm : ∀ k, k ≤ 2 * m + 1 →
      weightLevel k (majority (m + 1)) ≤ weightLevel k (majority m) := by
    intro k hk
    rcases Nat.even_or_odd k with hkev | hkodd
    · rw [majority_weightLevel_even _ _ hkev, majority_weightLevel_even _ _ hkev]
    · exact le_of_lt (majority_weight_strictAnti m k hkodd hk)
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

**Proof sketch.** Express both stabilities as generating functions of their level weights.
Parseval gives equal total mass, and summation by parts transfers the prefix comparison to
the generating functions. -/
theorem majority_noiseStability_antitone {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (m : ℕ) :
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
  exact sum_pow_mul_le_of_prefix_le hρ0 hρ1 _ _ (majority_prefix_weight_le m) htot

/-! ## Uniform level and tail asymptotics -/

/-- An even-length sum with vanishing even terms can be grouped by odd indices. -/
private lemma sum_odd_levels (f : ℕ → ℝ) (heven : ∀ j, f (2 * j) = 0) (r : ℕ) :
    ∑ j ∈ Finset.range (2 * r), f j = ∑ j ∈ Finset.range r, f (2 * j + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, heven, add_zero, ih, Finset.sum_range_succ]

/-- Parseval pairs the lower odd levels with the reflected upper odd levels. -/
private lemma majority_sum_paired_odd (r : ℕ) :
    ∑ p ∈ Finset.range (r + 1),
      (weightLevel (2 * p + 1) (majority (2 * r + 1)) +
        weightLevel (2 * (2 * r + 1 - p) + 1) (majority (2 * r + 1))) = 1 := by
  let f := fun p : ℕ ↦ weightLevel (2 * p + 1) (majority (2 * r + 1))
  change ∑ p ∈ Finset.range (r + 1), (f p + f (2 * r + 1 - p)) = 1
  rw [Finset.sum_add_distrib,
    ← Finset.sum_range_reflect (fun i ↦ f (2 * r + 1 - i)) (r + 1)]
  have hrefl : (∑ p ∈ Finset.range (r + 1), f (2 * r + 1 - (r + 1 - 1 - p))) =
      ∑ p ∈ Finset.range (r + 1), f ((r + 1) + p) := by
    refine Finset.sum_congr rfl (fun p hp ↦ congrArg f ?_)
    rw [Finset.mem_range] at hp
    omega
  rw [hrefl, ← Finset.sum_range_add, show r + 1 + (r + 1) = (2 * r + 1) + 1 by omega]
  exact (sum_odd_levels (fun k ↦ weightLevel k (majority (2 * r + 1)))
    (fun j ↦ majority_weightLevel_even _ _ ⟨j, by ring⟩) _).symm.trans
      (sum_weightLevel_eq_one (majority_isPmOne (2 * r + 1)))

/-- The paired lower and upper odd weights exceed the limiting lower weight by at most
six times the limiting weight times its degree-to-dimension ratio.

**Proof sketch.** Bound the low level by the finite-dimensional estimate. Duality expresses
the high level as a multiple of the low level, and its denominator is at least half the arity. -/
private lemma majority_paired_weight_error
    (r p : ℕ) (hp : p < r + 1) :
    0 ≤ (weightLevel (2 * p + 1) (majority (2 * r + 1)) +
      weightLevel (2 * (2 * r + 1 - p) + 1) (majority (2 * r + 1))) -
      majorityLimitWeight (2 * p + 1) ∧
    (weightLevel (2 * p + 1) (majority (2 * r + 1)) +
      weightLevel (2 * (2 * r + 1 - p) + 1) (majority (2 * r + 1))) -
      majorityLimitWeight (2 * p + 1) ≤
        (6 / (2 * ((2 * r + 1 : ℕ) : ℝ) + 1)) *
          ((2 * (p : ℝ) + 1) * majorityLimitWeight (2 * p + 1)) := by
  let m := 2 * r + 1
  let k := 2 * p + 1
  let q := 2 * (m - p) + 1
  have hk : k ≤ (2 * m + 1) / 2 := by dsimp [k, m]; omega
  have h := majority_weight_bounds m k ⟨p, rfl⟩ hk
  have hL : 0 ≤ majorityLimitWeight k := by
    change 0 ≤ majorityLimitWeight (2 * p + 1)
    rw [majorityLimitWeight_odd]
    exact div_nonneg (mul_nonneg (by positivity) (normalizedCentralBinom_pos p).le) (by positivity)
  have hq : 2 * m + 2 - k = q := by dsimp [m, k, q]; omega
  have hqR : (2 : ℝ) * m + 2 - k = (q : ℝ) := by
    have he := congrArg (fun n : ℕ ↦ (n : ℝ)) hq
    push_cast [Nat.cast_sub (show k ≤ 2 * m + 2 by omega)] at he
    exact he
  have hcast : (k : ℝ) = 2 * (p : ℝ) + 1 := by simp [k]
  have hkn : (2 : ℝ) * k ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast (show 2 * k ≤ 2 * m + 1 by omega)
  have hsmall : 2 * (k : ℝ) / (2 * (m : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr hkn
  have hratio : (k : ℝ) / q ≤ 2 * (k : ℝ) / (2 * (m : ℝ) + 1) := by
    have hqpos : 0 < (q : ℝ) := by dsimp [q]; positivity
    apply (div_le_div_iff₀ hqpos (by positivity)).mpr
    rw [← hqR]
    nlinarith only [hkn, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (show
      0 ≤ 2 * (m : ℝ) + 1 - 2 * k by linarith)]
  have hW : weightLevel k (majority m) ≤ 2 * majorityLimitWeight k :=
    h.2.trans (mul_le_mul_of_nonneg_right (by linarith) hL)
  have hpaired : weightLevel q (majority m) ≤
      (2 * (k : ℝ) / (2 * (m : ℝ) + 1)) * (2 * majorityLimitWeight k) := by
    rw [← hq, majority_weight_duality m k (by omega), hqR]
    exact mul_le_mul hratio hW (weightLevel_nonneg _ _) (by positivity)
  change 0 ≤ (weightLevel k (majority m) + weightLevel q (majority m)) - majorityLimitWeight k ∧
    (weightLevel k (majority m) + weightLevel q (majority m)) - majorityLimitWeight k ≤
      (6 / (2 * (m : ℝ) + 1)) * ((2 * (p : ℝ) + 1) * majorityLimitWeight k)
  refine ⟨by linarith [weightLevel_nonneg q (majority m), h.1], ?_⟩
  rw [← hcast]
  calc
    _ ≤ ((1 + 2 * (k : ℝ) / (2 * (m : ℝ) + 1)) * majorityLimitWeight k +
        (2 * (k : ℝ) / (2 * (m : ℝ) + 1)) * (2 * majorityLimitWeight k)) -
        majorityLimitWeight k := by gcongr; exact h.2
    _ = _ := by ring

/-- The limiting weights of odd levels sum to one. Pairing the finite weights by duality
bounds the deficit of a limiting prefix by a constant times a tie probability.

**Proof sketch.** Pair each low odd level with its reflected high level. The errors relative to
the limiting prefix sum are bounded by the sum of the degree-weighted limiting coefficients
divided by the arity. The sum telescopes using the central binomial recurrence. -/
private lemma tendsto_sum_majorityLimitWeight_one :
    Filter.Tendsto (fun r : ℕ ↦ ∑ p ∈ Finset.range r, majorityLimitWeight (2 * p + 1))
      Filter.atTop (nhds 1) := by
  apply (Filter.tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ dist_nonneg)
    (g := fun r : ℕ ↦ (12 / Real.pi) * normalizedCentralBinom (r + 1))
  · intro r
    have hsum := Finset.sum_le_sum fun p hp ↦
      (majority_paired_weight_error r p (Finset.mem_range.mp hp)).2
    have hsum0 := Finset.sum_nonneg fun p hp ↦
      (majority_paired_weight_error r p (Finset.mem_range.mp hp)).1
    rw [Finset.sum_sub_distrib, majority_sum_paired_odd] at hsum hsum0
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hsum0]
    refine hsum.trans ?_
    rw [← Finset.mul_sum]
    have hmul (p : ℕ) : (2 * (p : ℝ) + 1) * majorityLimitWeight (2 * p + 1) =
        (2 / Real.pi) * normalizedCentralBinom p := by
      rw [majorityLimitWeight_odd, mul_comm, div_mul_cancel₀ _ (by positivity)]
    simp_rw [hmul]
    rw [← Finset.mul_sum, sum_normalizedCentralBinom]
    push_cast
    have hh : (2 * ((r : ℝ) + 1)) / (2 * (2 * (r : ℝ) + 1) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) r]
    calc
      _ = (2 * ((r : ℝ) + 1) / (2 * (2 * (r : ℝ) + 1) + 1)) *
          ((12 / Real.pi) * normalizedCentralBinom (r + 1)) := by ring
      _ ≤ _ := mul_le_of_le_one_left
        (mul_nonneg (by positivity) (normalizedCentralBinom_pos _).le) hh
  · simpa using (((Filter.tendsto_add_atTop_iff_nat 1).mpr
      tendsto_normalizedCentralBinom_zero).const_mul (12 / Real.pi))

/-- Negative half-integer powers as reciprocals of powers of a square root. -/
private lemma rpow_neg_half_nat {x : ℝ} (hx : 0 ≤ x) (a : ℕ) :
    Real.rpow x (-(a : ℝ) / 2) = ((Real.sqrt x) ^ a)⁻¹ := by
  change x ^ (-(a : ℝ) / 2) = _
  rw [neg_div, Real.rpow_neg hx, show (a : ℝ) / 2 = (1 / 2) * a by ring,
    Real.rpow_mul_natCast hx, Real.sqrt_eq_rpow]

/-- The majority level estimate applies uniformly to a prefix when the odd arity is at least
twice the squared endpoint. -/
private lemma majority_asymptotic_prefix_range {m q p : ℕ}
    (h : 2 * (2 * q + 1) ^ 2 ≤ 2 * m + 1) (hp : p ≤ q) :
    2 * p + 1 ≤ (2 * m + 1) / 2 := by
  have : 2 * q + 1 ≤ (2 * q + 1) ^ 2 := by nlinarith
  omega

/-- At dimension at least twice the squared level, the finite weight has relative error at
most three over the level.

**Proof sketch.** Multiply the relative bounds from Wallis and the finite-dimensional estimate.
Each correction is bounded by the reciprocal degree. -/
private lemma majority_weightLevel_relative {m q : ℕ} (h : 2 * (2 * q + 1) ^ 2 ≤ 2 * m + 1) :
    let k : ℝ := 2 * (q : ℝ) + 1
    let C : ℝ := (2 / Real.pi) ^ (3 / 2 : ℝ)
    |weightLevel (2 * q + 1) (majority m) / (C / (Real.sqrt k) ^ 3) - 1| ≤ 3 / k := by
  let k : ℝ := 2 * (q : ℝ) + 1
  let n : ℝ := 2 * (m : ℝ) + 1
  let A : ℝ := (2 / Real.pi) ^ (3 / 2 : ℝ) / (Real.sqrt k) ^ 3
  have hA : 0 < A := by dsimp [A, k]; positivity
  have hnk : 2 * k ^ 2 ≤ n := by
    dsimp [k, n]
    exact_mod_cast h
  have hk : 1 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) q]
  have hdiv : 2 * k / n ≤ 1 / k := by
    rw [div_le_div_iff₀ (by dsimp [n]; positivity) (by linarith)]
    convert hnk using 1 <;> ring
  have hf := (majority_weight_tendsto (2 * q + 1) ⟨q, rfl⟩).2 m
    (majority_asymptotic_prefix_range h le_rfl)
  have hlimit := majorityLimitWeight_sqrt_bounds q
  change |weightLevel (2 * q + 1) (majority m) / A - 1| ≤ 3 / k
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hA).mpr (by
    rw [one_mul]; exact hlimit.1.trans hf.1))), sub_le_iff_le_add]
  apply (div_le_iff₀ hA).mpr
  calc
    weightLevel (2 * q + 1) (majority m) ≤
        (1 + 2 * k / n) * majorityLimitWeight (2 * q + 1) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ← mul_assoc]
        using hf.2
    _ ≤ (1 + 1 / k) * ((1 + 1 / k) * A) := by
      exact mul_le_mul (by linarith) hlimit.2 (hA.le.trans hlimit.1) (by positivity)
    _ ≤ (3 / k + 1) * A := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hA.le
      have hb : (1 / k) ^ 2 ≤ 1 / k := by
        rw [pow_two]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr hk)
      ring_nf at hb ⊢
      linarith only [hb]

/-- For a Boolean function, the tail is one minus the corresponding level prefix. -/
private lemma fourierWeightAbove_eq_one_sub_prefix {n k : ℕ} {f : BooleanFunc n}
    (hf : isPmOne f) (hk : k ≤ n) :
    fourierWeightAbove k f = 1 - ∑ p ∈ Finset.range (k + 1), weightLevel p f := by
  have h := sum_fourier_sq_eq_sum_weightLevel (fun p ↦ if k < p then (1 : ℝ) else 0) f
  simp_rw [ite_mul, one_mul, zero_mul] at h
  rw [fourierWeightAbove_eq, h, ← Finset.sum_filter]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1))
    (fun p ↦ k < p) (fun p ↦ weightLevel p f)
  have hprefix : (Finset.range (n + 1)).filter (fun p ↦ ¬ k < p) = Finset.range (k + 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [sum_weightLevel_eq_one hf, hprefix] at hsplit
  linarith only [hsplit]

/-- The prefix excess is nonnegative and bounded by a weighted sum of limiting coefficients.

**Proof sketch.** Add the finite-dimensional error bound at each level. In the upper bound,
multiplying by the level cancels the denominator in the limiting weight formula. -/
private lemma majority_prefix_excess_bound (m q : ℕ) (h : 2 * (2 * q + 1) ^ 2 ≤ 2 * m + 1) :
    let n : ℝ := 2 * (m : ℝ) + 1
    let D := (∑ p ∈ Finset.range (q + 1), weightLevel (2 * p + 1) (majority m)) -
      (∑ p ∈ Finset.range (q + 1), majorityLimitWeight (2 * p + 1))
    0 ≤ D ∧
      D ≤ (2 / n) * ((2 / Real.pi) * (2 * ((q + 1 : ℕ) : ℝ) * normalizedCentralBinom (q + 1))) := by
  dsimp only
  rw [← Finset.sum_sub_distrib]
  have hb (p : ℕ) (hp : p ∈ Finset.range (q + 1)) :=
    (majority_weight_tendsto (2 * p + 1) ⟨p, rfl⟩).2 m
      (majority_asymptotic_prefix_range h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)))
  refine ⟨Finset.sum_nonneg fun p hp ↦ sub_nonneg.mpr (hb p hp).1, ?_⟩
  rw [← sum_normalizedCentralBinom, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  calc
    _ ≤ (2 * ((2 * p + 1 : ℕ) : ℝ) / (2 * (m : ℝ) + 1)) *
          majorityLimitWeight (2 * p + 1) := by linarith only [(hb p hp).2]
    _ = _ := by
      rw [majorityLimitWeight_odd]
      push_cast
      field_simp

/-- With arity at least twice the squared level, the prefix error is at most two over the
level times the leading asymptotic tail.

**Proof sketch.** The weighted prefix bound grows at most as the square root of the level, and the
prefix excess is bounded by this quantity divided by the arity. -/
private lemma majority_prefix_excess_relative (m q : ℕ) (h : 2 * (2 * q + 1) ^ 2 ≤ 2 * m + 1) :
    let k : ℝ := 2 * (q : ℝ) + 1
    let C : ℝ := (2 / Real.pi) ^ (3 / 2 : ℝ)
    let D := (∑ p ∈ Finset.range (q + 1), weightLevel (2 * p + 1) (majority m)) -
      (∑ p ∈ Finset.range (q + 1), majorityLimitWeight (2 * p + 1))
    0 ≤ D ∧ D ≤ (2 / k) * (C / Real.sqrt k) := by
  let k : ℝ := 2 * (q : ℝ) + 1
  let n : ℝ := 2 * (m : ℝ) + 1
  let C : ℝ := (2 / Real.pi) ^ (3 / 2 : ℝ)
  have hk : 0 < k := by dsimp [k]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have hnk : 2 * k ^ 2 ≤ n := by
    dsimp [k, n]
    exact_mod_cast h
  have hfrac : 4 * k / n ≤ 2 / k := by
    rw [div_le_div_iff₀ hn hk]
    nlinarith only [hnk]
  have hb := majority_prefix_excess_bound m q h
  refine ⟨hb.1, hb.2.trans ?_⟩
  calc
    _ ≤ (2 / n) * (2 * C * Real.sqrt k) :=
      mul_le_mul_of_nonneg_left (majority_weighted_prefix_bound q) (by positivity)
    _ = (4 * k / n) * (C / Real.sqrt k) := by
      field_simp
      nlinarith only [congrArg (fun t : ℝ ↦ C * t) (Real.sq_sqrt hk.le)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hfrac (by dsimp [C]; positivity)

/-- The finite majority tail is within three over the level of its leading relative asymptotic.

**Proof sketch.** By Parseval the tail excess is the negative of the prefix excess. Combine its
bound with the estimate on the limiting tail. -/
private lemma majority_weightAbove_relative (m q : ℕ)
    (h : 2 * (2 * q + 1) ^ 2 ≤ 2 * m + 1) :
    let k : ℝ := 2 * (q : ℝ) + 1
    let C : ℝ := (2 / Real.pi) ^ (3 / 2 : ℝ)
    |fourierWeightAbove (2 * q + 1) (majority m) / (C / Real.sqrt k) - 1| ≤ 3 / k := by
  let k : ℝ := 2 * (q : ℝ) + 1
  let C : ℝ := (2 / Real.pi) ^ (3 / 2 : ℝ)
  let B := C / Real.sqrt k
  have hB : 0 < B := by dsimp [B, k]; positivity
  have hfinite := fourierWeightAbove_eq_one_sub_prefix (majority_isPmOne m)
    (show 2 * q + 1 ≤ 2 * m + 1 by
      have := majority_asymptotic_prefix_range h le_rfl
      omega)
  rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega,
    sum_odd_levels (fun j ↦ weightLevel j (majority m))
      (fun j ↦ majority_weightLevel_even m _ ⟨j, by omega⟩)] at hfinite
  let T := 1 - ∑ p ∈ Finset.range (q + 1), majorityLimitWeight (2 * p + 1)
  let F := fourierWeightAbove (2 * q + 1) (majority m)
  have hL : |T / B - 1| ≤ 1 / k :=
    by simpa only [T, B, C, k, majority_constant_eq_sqrt] using
      limiting_tail_relative q tendsto_sum_majorityLimitWeight_one
  have hdiff : |F / B - T / B| ≤ 2 / k := by
    have hd := majority_prefix_excess_relative m q h
    rw [div_sub_div_same F T B, abs_div, abs_of_pos hB, div_le_iff₀ hB]
    change |fourierWeightAbove (2 * q + 1) (majority m) - T| ≤ _
    rw [hfinite]
    change |(1 - ∑ p ∈ Finset.range (q + 1), weightLevel (2 * p + 1) (majority m)) -
      (1 - ∑ p ∈ Finset.range (q + 1), majorityLimitWeight (2 * p + 1))| ≤ _
    rw [sub_sub_sub_cancel_left, ← abs_sub_comm, abs_of_nonneg hd.1]
    exact hd.2
  change |F / B - 1| ≤ 3 / k
  calc
    _ ≤ |F / B - T / B| + |T / B - 1| := abs_sub_le _ _ _
    _ ≤ 2 / k + 1 / k := add_le_add hdiff hL
    _ = _ := by ring

/-- Uniformly when odd `k` grows and the odd majority arity `n = 2m+1` is at least `2k²`, the
level-`k` weight and the tail above `k` have the Chapter 5 asymptotics. The existential constant is
an explicit rendering of the two `O(1/k)` terms. [OD14, Cor. 5.23]

**Proof sketch.** Wallis gives the relative estimate for each limiting odd level. The limiting
tail telescopes against drops in the normalized central binomial coefficients. Compare the finite
and limiting tails through their prefixes, whose difference is controlled by the sum of the
degree-weighted limiting coefficients. -/
theorem majority_weight_asymptotics :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m k : ℕ, Odd k → 0 < k → 2 * k ^ 2 ≤ 2 * m + 1 →
      |weightLevel k (majority m) /
            ((2 / Real.pi) ^ (3 / 2 : ℝ) * Real.rpow k (-3 / 2 : ℝ)) - 1| ≤ C / k ∧
        |fourierWeightAbove k (majority m) /
            ((2 / Real.pi) ^ (3 / 2 : ℝ) * Real.rpow k (-1 / 2 : ℝ)) - 1| ≤ C / k := (by
  refine ⟨3, by positivity, ?_⟩
  rintro m _ ⟨q, rfl⟩ _ h
  constructor
  · rw [show (-3 / 2 : ℝ) = -((3 : ℕ) : ℝ) / 2 by norm_num,
      rpow_neg_half_nat (by positivity), ← div_eq_mul_inv]
    push_cast
    exact majority_weightLevel_relative h
  · rw [show (-1 / 2 : ℝ) = -((1 : ℕ) : ℝ) / 2 by norm_num,
      rpow_neg_half_nat (by positivity), pow_one, ← div_eq_mul_inv]
    push_cast
    exact majority_weightAbove_relative m q h
)

end ThresholdFunctions
end BooleanAnalysis
