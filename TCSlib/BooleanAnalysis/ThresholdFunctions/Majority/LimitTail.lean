/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/
import TCSlib.BooleanAnalysis.ThresholdFunctions.Majority.CentralBinomial

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# The limiting level weights of majority

## Main definitions

* `majorityLimitWeight`: the coefficients of the arcsine stability formula.

## Main results

* `majorityLimitWeight_sqrt_bounds`: the Wallis estimates for one odd-level coefficient.
* `limiting_tail_relative`: the relative error in the tail, assuming the coefficients sum to one.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, §5.3.
-/

open scoped BigOperators Topology

namespace BooleanAnalysis.ThresholdFunctions

/-- The coefficient of `ρᵏ` in `(2/π) * arcsin ρ`, equivalently the limiting level-`k`
Fourier weight of majority. It is zero on even levels.

[OD14, Eq. (5.10)] -/
noncomputable def majorityLimitWeight (k : ℕ) : ℝ :=
  if Odd k then
    4 / (Real.pi * k * 2 ^ k) * Nat.choose (k - 1) ((k - 1) / 2)
  else 0

namespace MajoritySpectrum

/-- The odd limiting weight in terms of the normalized central binomial coefficient. [OD14, Eq. (5.10)] -/
lemma majorityLimitWeight_odd (p : ℕ) :
    majorityLimitWeight (2 * p + 1) =
      (2 / Real.pi) * normalizedCentralBinom p / (2 * (p : ℝ) + 1) := by
  rw [majorityLimitWeight, if_pos (show Odd (2 * p + 1) from ⟨p, rfl⟩),
    show 2 * p + 1 - 1 = 2 * p by omega, show 2 * p / 2 = p by omega,
    normalizedCentralBinom_eq, pow_succ]
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

/-- The leading constant in the majority spectrum is the cube of a square root. -/
lemma majority_constant_eq_sqrt :
    (2 / Real.pi) ^ (3 / 2 : ℝ) = (2 / Real.pi) * Real.sqrt (2 / Real.pi) := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
    Real.rpow_one, Real.sqrt_eq_rpow]

/-- Wallis bounds the odd limiting weight by its leading asymptotic term and a correction
of relative size at most one over the level. [OD14, Cor. 5.23]

**Proof sketch.** Compare the squared normalized binomial coefficient to the squared leading
term using Wallis, then multiply by the common prefactor from the level formula. -/
lemma majorityLimitWeight_sqrt_bounds (q : ℕ) :
    let k : ℝ := 2 * (q : ℝ) + 1
    let C : ℝ := (2 / Real.pi) ^ (3 / 2 : ℝ)
    C / (Real.sqrt k) ^ 3 ≤ majorityLimitWeight (2 * q + 1) ∧
      majorityLimitWeight (2 * q + 1) ≤ (1 + 1 / k) * (C / (Real.sqrt k) ^ 3) := by
  let k : ℝ := 2 * (q : ℝ) + 1
  let a : ℝ := 2 / Real.pi
  have hk : 0 < k := by dsimp [k]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : 1 ≤ 1 + 1 / k := by linarith [show 0 ≤ 1 / k by positivity]
  have hLo : Real.sqrt a ≤ Real.sqrt k * normalizedCentralBinom q := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (normalizedCentralBinom_pos q).le)).mp
    rw [Real.sq_sqrt ha.le, mul_pow, Real.sq_sqrt hk.le]
    exact (normalizedCentralBinom_bounds q).1
  have hHi : Real.sqrt k * normalizedCentralBinom q ≤ (1 + 1 / k) * Real.sqrt a := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (normalizedCentralBinom_pos q).le)
      (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hk.le, mul_pow, Real.sq_sqrt ha.le]
    refine (normalizedCentralBinom_bounds q).2.trans ?_
    change a * (1 + 1 / k) ≤ (1 + 1 / k) ^ 2 * a
    calc
      _ = (1 + 1 / k) * (1 * a) := by ring
      _ ≤ (1 + 1 / k) * ((1 + 1 / k) * a) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA ha.le) (by positivity)
      _ = _ := by ring
  have hLv : majorityLimitWeight (2 * q + 1) =
      (a / (k * Real.sqrt k)) * (Real.sqrt k * normalizedCentralBinom q) := by
    rw [majorityLimitWeight_odd]
    change a * normalizedCentralBinom q / k = _
    field_simp
  have hMain : (2 / Real.pi) ^ (3 / 2 : ℝ) / (Real.sqrt k) ^ 3 =
      (a / (k * Real.sqrt k)) * Real.sqrt a := by
    rw [majority_constant_eq_sqrt, pow_succ _ 2, Real.sq_sqrt hk.le]
    ring
  change _ / (Real.sqrt k) ^ 3 ≤ _ ∧ _ ≤ (1 + 1 / k) * (_ / (Real.sqrt k) ^ 3)
  rw [hLv, hMain]
  refine ⟨mul_le_mul_of_nonneg_left hLo (by positivity), ?_⟩
  calc
    _ ≤ (a / (k * Real.sqrt k)) * ((1 + 1 / k) * Real.sqrt a) :=
      mul_le_mul_of_nonneg_left hHi (by positivity)
    _ = _ := by ring

/-- The endpoint formula for the weighted limiting prefix grows at most as twice the square
root of the level. [OD14, Cor. 5.23 (proof)]

**Proof sketch.** Use the upper Wallis bound at the index `q + 1`. The factor `2(q + 1)`
absorbs one square-root denominator, leaving growth at most of order the square root of the level. -/
lemma majority_weighted_prefix_bound (q : ℕ) :
    let C : ℝ := (2 / Real.pi) ^ (3 / 2 : ℝ)
    (2 / Real.pi) * (2 * ((q + 1 : ℕ) : ℝ) * normalizedCentralBinom (q + 1)) ≤
      2 * C * Real.sqrt (2 * (q : ℝ) + 1) := by
  let a : ℝ := 2 / Real.pi
  let d : ℝ := 2 * ((q + 1 : ℕ) : ℝ)
  let k : ℝ := 2 * (q : ℝ) + 1
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hdc : d * normalizedCentralBinom (q + 1) ≤ Real.sqrt d * Real.sqrt a := by
    apply (sq_le_sq₀ (mul_nonneg hd (normalizedCentralBinom_pos _).le) (by positivity)).mp
    simp only [mul_pow, Real.sq_sqrt hd, Real.sq_sqrt ha]
    calc
      _ = d * (d * normalizedCentralBinom (q + 1) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (normalizedCentralBinom_sq_upper le_rfl) (by
        dsimp [d]; positivity)
  have hs : Real.sqrt d ≤ 2 * Real.sqrt k := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by dsimp [k]; positivity)]
    dsimp [d, k]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) q]
  dsimp only
  rw [majority_constant_eq_sqrt]
  change a * (d * normalizedCentralBinom (q + 1)) ≤ 2 * (a * Real.sqrt a) * Real.sqrt k
  calc
    _ ≤ a * (Real.sqrt d * Real.sqrt a) :=
      mul_le_mul_of_nonneg_left hdc (by dsimp [a]; positivity)
    _ ≤ a * ((2 * Real.sqrt k) * Real.sqrt a) := by gcongr
    _ = _ := by ring

/-- The odd limiting weight is a normalized binomial drop times (1+1/(2p+1)). -/
private lemma majorityLimitWeight_eq_binom_sub (p : ℕ) :
    majorityLimitWeight (2 * p + 1) =
      (1 + 1 / (2 * (p : ℝ) + 1)) *
        ((2 / Real.pi) * normalizedCentralBinom p - (2 / Real.pi) * normalizedCentralBinom (p + 1)) := by
  rw [majorityLimitWeight_odd, normalizedCentralBinom_succ]
  field_simp [Real.pi_ne_zero]
  ring

/-- Summing the normalized central binomial drops bounds the tail by its first binomial
term times `2/π`, with relative error at most `1/(2q+3)`.

**Proof sketch.** For each odd degree, bound its limiting weight above and below by a
multiple of the corresponding binomial drop. Sum the inequalities over a finite segment and
take its endpoint to infinity. -/
private lemma limiting_tail_binom_bounds (q : ℕ)
    (hl : Filter.Tendsto (fun n ↦ ∑ p ∈ Finset.range n, majorityLimitWeight (2 * p + 1))
      Filter.atTop (nhds 1)) :
    (2 / Real.pi) * normalizedCentralBinom (q + 1) ≤
      1 - ∑ p ∈ Finset.range (q + 1), majorityLimitWeight (2 * p + 1) ∧
    1 - (∑ p ∈ Finset.range (q + 1), majorityLimitWeight (2 * p + 1)) ≤
      (1 + 1 / (2 * ((q + 1 : ℕ) : ℝ) + 1)) * ((2 / Real.pi) * normalizedCentralBinom (q + 1)) := by
  let b (p : ℕ) := (2 / Real.pi) * normalizedCentralBinom p
  let L (p : ℕ) := majorityLimitWeight (2 * p + 1)
  let A := 1 + 1 / (2 * ((q + 1 : ℕ) : ℝ) + 1)
  have hb : Filter.Tendsto b Filter.atTop (nhds 0) := by
    simpa [b] using tendsto_normalizedCentralBinom_zero.const_mul (2 / Real.pi)
  have hterms (p : ℕ) (hp : q + 1 ≤ p) :
      b p - b (p + 1) ≤ L p ∧ L p ≤ A * (b p - b (p + 1)) := by
    have hdrop : 0 ≤ b p - b (p + 1) := by
      dsimp [b]
      rw [normalizedCentralBinom_succ, sub_nonneg, ← mul_assoc]
      refine mul_le_of_le_one_right
        (mul_nonneg (by positivity) (normalizedCentralBinom_pos p).le) ?_
      exact (div_le_one (by positivity)).mpr (by linarith)
    change b p - b (p + 1) ≤ majorityLimitWeight (2 * p + 1) ∧ _
    rw [show L p = _ from majorityLimitWeight_eq_binom_sub p, majorityLimitWeight_eq_binom_sub]
    refine ⟨le_mul_of_one_le_left hdrop (by linarith [show 0 ≤ 1 / (2 * (p : ℝ) + 1) by positivity]),
      mul_le_mul_of_nonneg_right ?_ hdrop⟩
    dsimp [A]
    gcongr
  have hsum (n : ℕ) :
      b (q + 1) - b (n + (q + 1)) ≤ (∑ p ∈ Finset.range (n + (q + 1)), L p) -
        (∑ p ∈ Finset.range (q + 1), L p) ∧
      (∑ p ∈ Finset.range (n + (q + 1)), L p) -
        (∑ p ∈ Finset.range (q + 1), L p) ≤ A * (b (q + 1) - b (n + (q + 1))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨hlo, hhi⟩ := hterms (n + (q + 1)) (by omega)
      rw [show n + 1 + (q + 1) = n + (q + 1) + 1 by omega, Finset.sum_range_succ]
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  have hprefix := (hl.comp (Filter.tendsto_add_atTop_nat (q + 1))).sub_const
    (∑ p ∈ Finset.range (q + 1), L p)
  have hb' := hb.comp (Filter.tendsto_add_atTop_nat (q + 1))
  exact ⟨by simpa only [sub_zero] using
      le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hb') hprefix (fun n ↦ (hsum n).1),
    by simpa only [sub_zero] using
      le_of_tendsto_of_tendsto' hprefix ((tendsto_const_nhds.sub hb').const_mul A) (fun n ↦ (hsum n).2)⟩

/-- The limiting tail has relative error at most (1/k) from the reciprocal-square-root
scale at the preceding odd degree `k = 2q + 1`. [OD14, Cor. 5.23]

**Proof sketch.** Telescoping bounds the tail by the normalized central coefficient at `q + 1`
times `2/π`, up to relative error `1/(2q+3)`. Apply Wallis to that coefficient and compare the
scales at adjacent odd indices. -/
lemma limiting_tail_relative (q : ℕ)
    (hl : Filter.Tendsto (fun n ↦ ∑ p ∈ Finset.range n, majorityLimitWeight (2 * p + 1))
      Filter.atTop (nhds 1)) :
    |(1 - (∑ p ∈ Finset.range (q + 1), majorityLimitWeight (2 * p + 1))) /
        ((2 / Real.pi) * Real.sqrt (2 / Real.pi) / Real.sqrt (2 * (q : ℝ) + 1)) - 1| ≤
      1 / (2 * (q : ℝ) + 1) := by
  let k : ℝ := 2 * (q : ℝ) + 1
  let a : ℝ := 2 / Real.pi
  let b : ℝ := Real.sqrt a / Real.sqrt k
  have hk : 1 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) q]
  have hk0 : 0 < k := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := div_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hk0)
  have hb2 : b ^ 2 = a / k := by
    rw [div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hk0.le]
  have hWallis := normalizedCentralBinom_bounds (q + 1)
  rw [show 2 * ((q + 1 : ℕ) : ℝ) + 1 = k + 2 by dsimp [k]; push_cast; ring] at hWallis
  have hlo : (1 - 1 / k) * b ≤ normalizedCentralBinom (q + 1) := by
    refine (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr ((div_le_one hk0).mpr hk)) hb.le)
      (normalizedCentralBinom_pos _).le).mp ?_
    rw [mul_pow, hb2]
    calc
      _ ≤ a / (k + 2) := by
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ hk0 (by positivity : 0 < k + 2)).mpr
        rw [mul_assoc, mul_left_comm ((1 - 1 / k) ^ 2) a]
        apply (mul_le_mul_iff_right₀ ha).mpr
        field_simp
        nlinarith
      _ ≤ _ := (div_le_iff₀ (by positivity : 0 < k + 2)).mpr (by
        rw [mul_comm]; exact hWallis.1)
  have hhi : normalizedCentralBinom (q + 1) ≤ b := by
    refine (sq_le_sq₀ (normalizedCentralBinom_pos _).le hb.le).mp ?_
    rw [hb2]
    calc
      _ ≤ a * (1 + 1 / (k + 2)) / (k + 2) :=
        (le_div_iff₀ (by positivity : 0 < k + 2)).mpr (by rw [mul_comm]; exact hWallis.2)
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by positivity : 0 < k + 2) hk0).mpr
        rw [mul_assoc]
        apply (mul_le_mul_iff_right₀ ha).mpr
        field_simp
        ring_nf
        linarith
  obtain ⟨hL, hU⟩ := limiting_tail_binom_bounds q hl
  rw [show 2 * ((q + 1 : ℕ) : ℝ) + 1 = k + 2 by dsimp [k]; push_cast; ring] at hU
  change |(1 - (∑ p ∈ Finset.range (q + 1), majorityLimitWeight (2 * p + 1))) /
    (a * Real.sqrt a / Real.sqrt k) - 1| ≤ 1 / k
  rw [mul_div_assoc, abs_le]
  refine ⟨?_, ?_⟩
  · have h := (le_div_iff₀ (mul_pos ha hb)).mpr
      ((show (1 - 1 / k) * (a * b) ≤ a * normalizedCentralBinom (q + 1) by
        rw [mul_left_comm]; gcongr).trans hL)
    linarith only [h]
  · have h := (div_le_iff₀ (mul_pos ha hb)).mpr (hU.trans
      (show (1 + 1 / (k + 2)) * (a * normalizedCentralBinom (q + 1)) ≤
          (1 + 1 / k) * (a * b) by
        refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hhi ha.le)
          (mul_nonneg ha.le (normalizedCentralBinom_pos _).le) (by positivity)
        gcongr
        linarith))
    linarith only [h]

end MajoritySpectrum

end BooleanAnalysis.ThresholdFunctions
