/-
Copyright (c) 2026 pjscruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pjscruggs
-/

import TCSlib.BooleanAnalysis.Basic

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# From parity moments to point masses

Suppose two samplers output bit strings. How accurately does agreement on their
parities control the probability of one particular output? The mean absolute
error over all parities bounds the absolute error on each individual output.
The two seed spaces can differ, and neither output law needs to be uniform.

## Main definitions

* `parityMoment μ S` sums a Walsh character against the point masses `μ`.
  It uses the weights as supplied, so a probability mass function gives a
  parity expectation without another factor of `2⁻ⁿ`.

## Main results

* `abs_sub_le_expect_abs_parityMoment_sub` bounds the difference at each point.
* `abs_sum_fiber_sub_le_expect_abs_parity_sub` applies this to weighted samplers.
* `exists_pos_of_expect_abs_parity_sub_lt` finds a seed of positive weight.
* `exists_eq_of_expect_abs_parity_sub_lt` transfers a hit between uniform samplers
  when the mean absolute error is strictly below the reference fiber probability.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014. Corrected edition, 2021, https://arxiv.org/abs/2105.10386.

The estimates and hitting criterion below are consequences of the Fourier
expansion and coefficient formula. We use `false` for the sign `+1` and `true`
for `-1` as in [OD14, Definition 1.2].
-/

namespace BooleanAnalysis

open scoped BigOperators

variable {n : ℕ}

/-- The parity moment of real masses on the cube is the sum of the masses
times the sign of the parity on the given subset of coordinates.
This uses the character of [OD14, Definition 1.2] with the supplied weights
in place of the uniform weight in [OD14, Proposition 1.8]. -/
noncomputable def parityMoment (μ : BooleanFunc n) (S : Finset (Fin n)) : ℝ :=
  ∑ b, μ b * chiS S b

/-- The parity moment is a weighted sum over all outputs. -/
lemma parityMoment_eq (μ : BooleanFunc n) (S : Finset (Fin n)) :
    parityMoment μ S = ∑ b, μ b * chiS S b := rfl

/-- A mass at a fixed point is the uniform average of all parity moments
multiplied by the corresponding signs at that point.
This rewrites [OD14, Theorem 1.1] using [OD14, Proposition 1.8].

**Proof sketch.** Expand the mass function in the Walsh basis. There are
as many parities as points, so the denominator in each Fourier coefficient
becomes the denominator of the average over parities. -/
theorem eq_expect_parityMoment_mul_chiS (μ : BooleanFunc n) (b : BoolCube n) :
    μ b = 𝔼 S : Finset (Fin n), parityMoment μ S * chiS S b := by
  rw [walsh_expansion μ b, Fintype.expect_eq_sum_div_card, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  rw [fourierCoeff_eq_expect, expect_eq_fintypeExpect, Fintype.expect_eq_sum_div_card,
    div_mul_eq_mul_div, parityMoment_eq]
  have hcard : Fintype.card (BoolCube n) = 2 ^ n := by
    change Fintype.card (Fin n → Bool) = 2 ^ n
    simp [Fintype.card_pi]
  simp [hcard, Fintype.card_finset]

/-- At every point, the absolute difference of two real mass functions is
at most the mean absolute difference of their parity moments, including the
empty parity. This holds in particular for any two probability laws.
It is a triangle inequality consequence of [OD14, Theorem 1.1].

**Proof sketch.** Subtract the expansions at the same point. Each term
is a moment difference multiplied by a sign of absolute value one. -/
theorem abs_sub_le_expect_abs_parityMoment_sub (μ ν : BooleanFunc n) (b : BoolCube n) :
    |μ b - ν b| ≤ 𝔼 S : Finset (Fin n), |parityMoment μ S - parityMoment ν S| := by
  rw [eq_expect_parityMoment_mul_chiS μ b, eq_expect_parityMoment_mul_chiS ν b,
    ← Finset.expect_sub_distrib]
  apply (Finset.abs_expect_le ..).trans
  apply Finset.expect_le_expect
  intro S _
  rw [← sub_mul, abs_mul]
  rcases sq_eq_one_iff.mp (chiS_sq_eq_one S b) with h | h <;> simp [h]

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The parity moment of the output masses of a weighted sampler equals
the weighted sum of parity signs on its seeds. This groups the sum for
the character in [OD14, Definition 1.2] by output. -/
lemma parityMoment_sum_fiber (X : α → BoolCube n) (w : α → ℝ) (S : Finset (Fin n)) :
    parityMoment (fun b => ∑ x, if X x = b then w x else 0) S =
      ∑ x, w x * chiS S (X x) := by
  rw [parityMoment_eq]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- For two weighted samplers the absolute difference of the total weights
of any two corresponding fibers is bounded by their mean absolute parity
error. This applies [OD14, Theorem 1.1] to the two output mass functions.
The weights may be signed and the samplers need not be injective. -/
theorem abs_sum_fiber_sub_le_expect_abs_parity_sub
    (X : α → BoolCube n) (Y : β → BoolCube n) (w : α → ℝ) (v : β → ℝ) (b : BoolCube n) :
    |(∑ x, if X x = b then w x else 0) - (∑ y, if Y y = b then v y else 0)| ≤
      𝔼 S : Finset (Fin n), |(∑ x, w x * chiS S (X x)) - (∑ y, v y * chiS S (Y y))| := by
  simpa only [parityMoment_sum_fiber] using abs_sub_le_expect_abs_parityMoment_sub
    (fun z => ∑ x, if X x = z then w x else 0) (fun z => ∑ y, if Y y = z then v y else 0) b

/-- If the mean absolute parity error is less than the reference weight of
a given output, the second sampler has a seed of positive weight producing
that output. This support consequence of [OD14, Theorem 1.1] allows signed
weights, so exhibiting a seed alone would give less information.

**Proof sketch.** Otherwise all weights in the second fiber are nonpositive.
Subtracting their sum leaves at least the reference weight, contradicting
the upper bound on the mass difference. -/
theorem exists_pos_of_expect_abs_parity_sub_lt
    (X : α → BoolCube n) (Y : β → BoolCube n) (w : α → ℝ) (v : β → ℝ) (b : BoolCube n)
    (h : (𝔼 S : Finset (Fin n), |(∑ x, w x * chiS S (X x)) - (∑ y, v y * chiS S (Y y))|) <
      (∑ x, if X x = b then w x else 0)) :
    ∃ y, Y y = b ∧ 0 < v y := by
  by_contra! hmiss
  have hb := abs_sum_fiber_sub_le_expect_abs_parity_sub X Y w v b
  have hz : (∑ y, if Y y = b then v y else 0) ≤ 0 := by
    apply Finset.sum_nonpos
    intro y _
    split
    · rename_i hy
      exact hmiss y hy
    · exact le_rfl
  exact ((sub_lt_self_iff _).mp ((le_abs_self _).trans_lt (hb.trans_lt h))).not_ge hz

/-- For uniform seed spaces the absolute probability error on any single
output is at most the mean absolute error in the expected parity signs.
This specializes the weighted consequence of [OD14, Theorem 1.1] to
constant seed weights. For empty seed spaces the averages are zero. -/
theorem abs_expect_fiber_sub_le_expect_abs_parity_sub
    (X : α → BoolCube n) (Y : β → BoolCube n) (b : BoolCube n) :
    |(𝔼 x, if X x = b then (1 : ℝ) else 0) - (𝔼 y, if Y y = b then (1 : ℝ) else 0)| ≤
      𝔼 S : Finset (Fin n), |(𝔼 x, chiS S (X x)) - (𝔼 y, chiS S (Y y))| := by
  have h := abs_sum_fiber_sub_le_expect_abs_parity_sub X Y
    (fun _ => 1 / (Fintype.card α : ℝ)) (fun _ => 1 / (Fintype.card β : ℝ)) b
  simp only [Fintype.expect_eq_sum_div_card, Finset.sum_div, ite_div, zero_div]
  simp only [div_mul_eq_mul_div, one_mul, Fintype.expect_eq_sum_div_card, Finset.sum_div] at h
  exact h

/-- If the mean absolute parity error between two uniform samplers is
strictly less than the first sampler's probability of a prescribed output,
the second sampler attains that output. This is a support consequence of
[OD14, Theorem 1.1] applied to the difference of their output laws.

**Proof sketch.** A missed output would give a zero second probability,
so the entire first probability would be bounded by the error. -/
theorem exists_eq_of_expect_abs_parity_sub_lt
    (X : α → BoolCube n) (Y : β → BoolCube n) (b : BoolCube n)
    (h : (𝔼 S : Finset (Fin n), |(𝔼 x, chiS S (X x)) - (𝔼 y, chiS S (Y y))|) <
      (𝔼 x, if X x = b then (1 : ℝ) else 0)) :
    ∃ y, Y y = b := by
  by_contra! hmiss
  have hb := abs_expect_fiber_sub_le_expect_abs_parity_sub X Y b
  have hz : (𝔼 y, if Y y = b then (1 : ℝ) else 0) = 0 := by simp [hmiss]
  rw [hz, sub_zero] at hb
  exact (not_lt.mpr ((le_abs_self _).trans hb)) h

end BooleanAnalysis
