/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecificLimits.Basic

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Wallis bounds for normalized central binomial coefficients

## Main definitions

* `normalizedCentralBinom`: the probability of a tie among an even number of fair bits.

## Main results

* `normalizedCentralBinom_bounds`: two-sided bounds from Wallis' product.
* `central_ratio_bounds`: bounds on the Wallis factor in an odd majority level weight.
* `sum_normalizedCentralBinom`: a telescoping formula for the prefix sums.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, §5.3.
-/

open scoped BigOperators
namespace BooleanAnalysis.ThresholdFunctions.MajoritySpectrum

open scoped Nat

/-- The probability that (2j) independent fair bits are balanced. -/
noncomputable def normalizedCentralBinom (j : ℕ) : ℝ :=
  (Nat.choose (2 * j) j : ℝ) / 2 ^ (2 * j)

/-- The tie probability is the middle binomial coefficient divided by the number of inputs. -/
lemma normalizedCentralBinom_eq (j : ℕ) :
    normalizedCentralBinom j = (Nat.choose (2 * j) j : ℝ) / 2 ^ (2 * j) := rfl

/-- The middle binomial coefficient is positive. -/
lemma normalizedCentralBinom_pos (j : ℕ) : 0 < normalizedCentralBinom j := by
  exact div_pos (by exact_mod_cast Nat.choose_pos (show j ≤ 2 * j by omega)) (by positivity)

/-- The central binomial recurrence with its coefficients in `ℝ`. -/
lemma central_choose_succ_mul_cast (j : ℕ) :
    ((2 * j + 2).choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
      2 * ((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1) := by
  have h := Nat.succ_mul_centralBinom_succ j
  rw [Nat.centralBinom, Nat.centralBinom, show 2 * (j + 1) = 2 * j + 2 by omega] at h
  have hcast : ((j + 1 : ℕ) : ℝ) * (2 * j + 2).choose (j + 1) =
      2 * ((2 * j + 1 : ℕ) : ℝ) * (2 * j).choose j := by exact_mod_cast h
  push_cast at hcast
  linear_combination hcast

/-- The normalized central binomial recurrence. -/
lemma normalizedCentralBinom_succ (j : ℕ) :
    normalizedCentralBinom (j + 1) =
      normalizedCentralBinom j * ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2)) := by
  rw [normalizedCentralBinom_eq, normalizedCentralBinom_eq,
    show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
  field_simp
  linear_combination central_choose_succ_mul_cast j

/-- The factorial quotient for the Wallis product is the reciprocal square of the normalized
central binomial coefficient, divided by (2j+1). -/
private lemma wallis_mul_normalizedCentralBinom_sq (j : ℕ) :
    Real.Wallis.W j * ((2 * (j : ℝ) + 1) * normalizedCentralBinom j ^ 2) = 1 := by
  have h : (Nat.choose (2 * j) j : ℝ) * (j ! : ℝ) * (j ! : ℝ) = ((2 * j)! : ℝ) := by
    exact_mod_cast (show Nat.choose (2 * j) j * j ! * j ! = (2 * j)! from by
      simpa only [show 2 * j - j = j by omega] using
        Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega))
  rw [Real.Wallis.W_eq_factorial_ratio, normalizedCentralBinom,
    show 4 * j = 2 * j * 2 by omega, pow_mul, ← h]
  field_simp [ne_of_gt (show (0 : ℝ) < Nat.choose (2 * j) j by
    exact_mod_cast Nat.choose_pos (show j ≤ 2 * j by omega))]

/-- The upper and lower Wallis bounds on the squared normalized central binomial coefficient.

**Proof sketch.** Multiply both Wallis inequalities by the squared tie probability times the
next odd integer. The factorial formula for the Wallis product makes that product one. -/
lemma normalizedCentralBinom_bounds (j : ℕ) :
    2 / Real.pi ≤ (2 * (j : ℝ) + 1) * normalizedCentralBinom j ^ 2 ∧
      (2 * (j : ℝ) + 1) * normalizedCentralBinom j ^ 2 ≤
        (2 / Real.pi) * (1 + 1 / (2 * (j : ℝ) + 1)) := by
  let a := (2 * (j : ℝ) + 1) * normalizedCentralBinom j ^ 2
  have ha : 0 < a := mul_pos (by positivity) (pow_pos (normalizedCentralBinom_pos j) 2)
  have hWa : Real.Wallis.W j * a = 1 := wallis_mul_normalizedCentralBinom_sq j
  change 2 / Real.pi ≤ a ∧ a ≤ _
  constructor
  · rw [div_le_iff₀ Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_right (Real.Wallis.W_le j) ha.le]
  · have h := mul_le_mul_of_nonneg_right (Real.Wallis.le_W j) ha.le
    rw [hWa, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity : 0 < 2 * (j : ℝ) + 2)] at h
    have hπ : 0 < Real.pi * (2 * (j : ℝ) + 1) := by positivity
    apply (mul_le_mul_iff_left₀ hπ).mp
    have he : ((2 / Real.pi) * (1 + 1 / (2 * (j : ℝ) + 1))) *
        (Real.pi * (2 * (j : ℝ) + 1)) = 2 * (2 * (j : ℝ) + 2) := by
      field_simp [Real.pi_ne_zero]
      ring
    rw [he]
    nlinarith only [h]

private lemma normalizedCentralBinom_sq_lower {j : ℕ} {N : ℝ} (hj : 2 * (j : ℝ) + 1 ≤ N) :
    2 / Real.pi ≤ N * normalizedCentralBinom j ^ 2 :=
  (normalizedCentralBinom_bounds j).1.trans (mul_le_mul_of_nonneg_right hj (sq_nonneg _))

/-- Scaling the squared tie probability by at most twice the half - dimension gives at
most `2 / π`. -/
lemma normalizedCentralBinom_sq_upper {j : ℕ} {D : ℝ} (hj : D ≤ 2 * (j : ℝ)) :
    D * normalizedCentralBinom j ^ 2 ≤ 2 / Real.pi := by
  set t : ℝ := 2 * (j : ℝ) + 1 with ht
  have htpos : 0 < t := by positivity
  have hs := (normalizedCentralBinom_bounds j).2
  change t * normalizedCentralBinom j ^ 2 ≤ (2 / Real.pi) * (1 + 1 / t) at hs
  have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ (t - 1) / t by
    rw [ht]; apply div_nonneg <;> linarith [Nat.cast_nonneg (α := ℝ) j])
  have hfrac : (t - 1) / t * (1 + 1 / t) ≤ 1 := by
    field_simp
    nlinarith
  calc
    D * normalizedCentralBinom j ^ 2 ≤ (t - 1) * normalizedCentralBinom j ^ 2 :=
      mul_le_mul_of_nonneg_right (by rw [ht]; linarith) (sq_nonneg _)
    _ = (t - 1) / t * (t * normalizedCentralBinom j ^ 2) := by field_simp
    _ ≤ _ := h.trans (by
      rw [mul_left_comm]
      exact mul_le_of_le_one_right (by positivity) hfrac)

/-- The product of the two Wallis factors in an odd majority level lies between one and
one plus twice the level-to-dimension ratio. [OD14, Thm. 5.22 (proof)]

**Proof sketch.** Square each probability and use Wallis with a common scale. For the lower
bound take the arity, and for the upper bound take the arity minus the level. The resulting
reciprocal bound is at most the claimed linear bound below the midpoint. -/
lemma central_ratio_bounds (p w : ℕ) (h : 2 * (p : ℝ) + 1 ≤ (2 * ((p + w : ℕ) : ℝ) + 1) / 2) :
    1 ≤ Real.pi * (2 * ((p + w : ℕ) : ℝ) + 1) / 2 * normalizedCentralBinom w * normalizedCentralBinom (p + w) ∧
    Real.pi * (2 * ((p + w : ℕ) : ℝ) + 1) / 2 * normalizedCentralBinom w * normalizedCentralBinom (p + w) ≤
      1 + 2 * (2 * (p : ℝ) + 1) / (2 * ((p + w : ℕ) : ℝ) + 1) := by
  set N : ℝ := 2 * ((p + w : ℕ) : ℝ) + 1 with hN
  set K : ℝ := 2 * (p : ℝ) + 1 with hK
  have hNpos : 0 < N := by positivity
  have hKpos : 0 < K := by positivity
  have hD : 0 < N - K := by linarith
  have hw := normalizedCentralBinom_pos w
  have hm := normalizedCentralBinom_pos (p + w)
  have hsmall : 2 * (w : ℝ) + 1 ≤ N := by rw [hN]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) p]
  have hlarge : N - K ≤ 2 * (w : ℝ) := by rw [hN, hK]; push_cast; linarith
  have prodLower : 2 / Real.pi ≤ N * (normalizedCentralBinom w * normalizedCentralBinom (p + w)) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      (2 / Real.pi) ^ 2 ≤ (N * normalizedCentralBinom w ^ 2) * (N * (normalizedCentralBinom (p + w)) ^ 2) := by
        rw [sq]
        exact mul_le_mul (normalizedCentralBinom_sq_lower hsmall)
          (normalizedCentralBinom_sq_lower le_rfl) (by positivity) (by positivity)
      _ = _ := by ring
  have prodUpper : (N - K) * (normalizedCentralBinom w * normalizedCentralBinom (p + w)) ≤ 2 / Real.pi := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      ((N - K) * (normalizedCentralBinom w * normalizedCentralBinom (p + w))) ^ 2 =
          ((N - K) * normalizedCentralBinom w ^ 2) * ((N - K) * (normalizedCentralBinom (p + w)) ^ 2) := by ring
      _ ≤ (2 / Real.pi) ^ 2 := by
        rw [pow_two (2 / Real.pi)]
        apply mul_le_mul (normalizedCentralBinom_sq_upper hlarge)
        · apply normalizedCentralBinom_sq_upper
          rw [hN, hK]
          push_cast
          linarith
        · positivity
        · positivity
  constructor
  · calc
      1 = (Real.pi / 2) * (2 / Real.pi) := by field_simp
      _ ≤ (Real.pi / 2) * (N * (normalizedCentralBinom w * normalizedCentralBinom (p + w))) :=
        mul_le_mul_of_nonneg_left prodLower (by positivity)
      _ = _ := by ring
  · calc
      _ = (Real.pi / 2) * (N * (normalizedCentralBinom w * normalizedCentralBinom (p + w))) := by ring
      _ ≤ N / (N - K) := by
        apply (le_div_iff₀ hD).mpr
        calc
          _ = (Real.pi * N / 2) * ((N - K) * (normalizedCentralBinom w * normalizedCentralBinom (p + w))) := by ring
          _ ≤ (Real.pi * N / 2) * (2 / Real.pi) := mul_le_mul_of_nonneg_left prodUpper (by positivity)
          _ = N := by field_simp
      _ ≤ 1 + 2 * K / N := by
        apply (div_le_iff₀ hD).mpr
        apply (le_of_sub_nonneg)
        calc
          _ = K * (N - 2 * K) / N := by field_simp; ring
          _ ≥ 0 := div_nonneg (mul_nonneg hKpos.le (by linarith)) hNpos.le

/-- The prefix sum of normalized central binomials telescopes. -/
lemma sum_normalizedCentralBinom (N : ℕ) :
    ∑ j ∈ Finset.range N, normalizedCentralBinom j = 2 * N * normalizedCentralBinom N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, normalizedCentralBinom_succ]
    push_cast
    field_simp

/-- The upper Wallis bound implies that the probability of a tie tends to zero.

**Proof sketch.** Bound the probability by the square root of a reciprocal linear function. -/
lemma tendsto_normalizedCentralBinom_zero :
    Filter.Tendsto normalizedCentralBinom Filter.atTop (nhds 0) := by
  apply squeeze_zero (fun j ↦ (normalizedCentralBinom_pos j).le)
    (g := fun j : ℕ ↦ Real.sqrt ((4 / Real.pi) / (2 * (j : ℝ) + 1)))
  · intro j
    rw [Real.le_sqrt (normalizedCentralBinom_pos j).le (by positivity),
      le_div_iff₀ (by positivity)]
    have hinv : (1 : ℝ) / (2 * (j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    calc
      _ ≤ (2 / Real.pi) * (1 + 1 / (2 * (j : ℝ) + 1)) := by
        rw [mul_comm]
        exact (normalizedCentralBinom_bounds j).2
      _ ≤ (2 / Real.pi) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 / Real.pi := by ring
  · have hn : Filter.Tendsto (fun j : ℕ ↦ 2 * (j : ℝ) + 1) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 2 by norm_num)).atTop_add
        tendsto_const_nhds
    simpa using (Filter.Tendsto.div_atTop (f := fun _ : ℕ ↦ 4 / Real.pi) tendsto_const_nhds hn).sqrt

end BooleanAnalysis.ThresholdFunctions.MajoritySpectrum
