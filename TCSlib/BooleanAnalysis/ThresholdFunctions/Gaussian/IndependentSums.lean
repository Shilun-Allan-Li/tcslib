/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import Mathlib.Probability.Independence.Integration
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.Concentration

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Leave-one-out concentration for independent sums

## Main definitions

The existing centered interval ramps and truncated squares are reused.

## Main results

The estimates compare interval probabilities with the expected truncated-square
energy of an independent sum. No normal approximation bound is assumed.

## References

* [CGS11] Louis H. Y. Chen, Larry Goldstein, and Qi-Man Shao,
  *Normal Approximation by Stein's Method*, Springer, 2011, Chapter 2,
  §2.3.1 (independent sums and the Stein identity).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace BooleanAnalysis.ThresholdFunctions

/-- A bounded interval ramp composed with a measurable random variable belongs
to every integrability class on a finite measure space. -/
lemma memLp_intervalRamp_comp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    {a b : ℝ} (hab : a ≤ b) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ intervalRamp a b (X ω)) p μ := by
  apply MemLp.of_bound ((lipschitzWith_intervalRamp a b).continuous.measurable.comp hX).aestronglyMeasurable ((b - a) / 2)
  exact Filter.Eventually.of_forall fun ω ↦ by
    simpa only [Function.comp_apply, Real.norm_eq_abs] using abs_intervalRamp_le hab (X ω)

/-- For independent mean-zero summands, pairing their sum with a bounded
measurable test equals the sum of its leave-one-out increments paired with each
summand. [CGS11, §2.3.1]

**Proof sketch.** Expand the sum in the left pairing. Each summand is independent
of the test evaluated on the other coordinates, so their product has expectation
zero. Subtract these zero terms and use linearity of integration. -/
private lemma integral_sum_mul_eq_sum_erase {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hInd : iIndepFun X μ) (hX : ∀ i, Measurable (X i))
    (hInt : ∀ i, Integrable (X i) μ) (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (r : ℝ → ℝ) (hr : Measurable r) (C : ℝ) (hC : ∀ x, |r x| ≤ C) :
    (∫ ω, (∑ i, X i ω) * r (∑ i, X i ω) ∂μ) =
      ∑ i, ∫ ω, X i ω * (r (∑ j, X j ω) -
        r (∑ j ∈ Finset.univ.erase i, X j ω)) ∂μ := by
  classical
  have hsum (s : Finset ι) : Measurable (fun ω ↦ ∑ j ∈ s, X j ω) :=
    Finset.measurable_sum _ (fun j _ ↦ hX j)
  have hmul (i : ι) (s : Finset ι) :
      Integrable (fun ω ↦ X i ω * r (∑ j ∈ s, X j ω)) μ := by
    simpa only [mul_comm] using
      (hInt i).bdd_mul (hr.comp (hsum s)).aestronglyMeasurable
        ⟨C, fun ω ↦ by simpa only [Real.norm_eq_abs] using hC (∑ j ∈ s, X j ω)⟩
  have hzero (i : ι) :
      (∫ ω, X i ω * r (∑ j ∈ Finset.univ.erase i, X j ω) ∂μ) = 0 := by
    have hind := (hInd.indepFun_finset_sum_of_notMem hX
      (Finset.notMem_erase i Finset.univ)).symm
    have hindr : IndepFun (X i) (fun ω ↦ r (∑ j ∈ Finset.univ.erase i, X j ω)) μ := by
      simpa only [Function.comp_def, Finset.sum_apply] using hind.comp measurable_id hr
    rw [hindr.integral_fun_mul_eq_mul_integral (hX i).aestronglyMeasurable
      (hr.comp (hsum _)).aestronglyMeasurable, hMean, zero_mul]
  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _ ↦ by simpa using hmul i Finset.univ)]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_sub]
  rw [integral_sub (by simpa using hmul i Finset.univ)
    (hmul i (Finset.univ.erase i)), hzero, sub_zero]

/-- Pairing an independent centered sum with a bounded measurable test equals
the sum of its increments when each summand is removed, paired with that
summand. [CGS11, §2.3.1]

**Proof sketch.** Apply the independence cancellation identity and identify the
sum over all other coordinates with the full sum minus the removed coordinate. -/
lemma integral_sum_mul_eq_sum_leave_one_out {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hInd : iIndepFun X μ) (hX : ∀ i, Measurable (X i))
    (hInt : ∀ i, Integrable (X i) μ) (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (r : ℝ → ℝ) (hr : Measurable r) (C : ℝ) (hC : ∀ x, |r x| ≤ C) :
    (∫ ω, (∑ i, X i ω) * r (∑ i, X i ω) ∂μ) =
      ∑ i, ∫ ω, X i ω * (r (∑ j, X j ω) - r ((∑ j, X j ω) - X i ω)) ∂μ := by
  classical
  rw [integral_sum_mul_eq_sum_erase μ X hInd hX hInt hMean r hr C hC]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext ω
  have he : (∑ j ∈ Finset.univ.erase i, X j ω) = (∑ j, X j ω) - X i ω := by
    have h := Finset.sum_erase_add (s := Finset.univ) (a := i)
      (f := fun j ↦ X j ω) (Finset.mem_univ i)
    linarith
  rw [he]

/-- Restricting an integrable random variable to an event loses at most its
expected absolute centered deviation relative to its mean times the event probability.

**Proof sketch.** Pointwise on the event, the value is at least its mean minus
its centered absolute deviation; off the event the same lower bound is nonpositive.
Integrate this inequality. -/
lemma integral_indicator_ge_mean_sub_deviation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {Q : Ω → ℝ} (hQ : Integrable Q μ)
    {A : Set Ω} (hA : MeasurableSet A) :
    (∫ ω, Q ω ∂μ) * (μ A).toReal -
        (∫ ω, |Q ω - ∫ t, Q t ∂μ| ∂μ) ≤
      ∫ ω, A.indicator Q ω ∂μ := by
  have hp (ω : Ω) :
      A.indicator (fun _ ↦ ∫ t, Q t ∂μ) ω - |Q ω - ∫ t, Q t ∂μ| ≤
        A.indicator Q ω := by
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω]
      linarith [neg_abs_le (Q ω - ∫ t, Q t ∂μ)]
    · simp only [Set.indicator_of_notMem hω]
      linarith [abs_nonneg (Q ω - ∫ t, Q t ∂μ)]
  have hd : Integrable (fun ω ↦ |Q ω - ∫ t, Q t ∂μ|) μ :=
    (hQ.sub (integrable_const _)).abs
  have hm : (∫ ω, A.indicator (fun _ ↦ ∫ t, Q t ∂μ) ω -
      |Q ω - ∫ t, Q t ∂μ| ∂μ) ≤ ∫ ω, A.indicator Q ω ∂μ :=
    integral_mono
      (((integrable_const (∫ t, Q t ∂μ)).indicator hA).sub
        hd) (hQ.indicator hA) hp
  rw [integral_sub ((integrable_const (∫ t, Q t ∂μ)).indicator hA)
    hd, integral_indicator_const _ hA,
    smul_eq_mul] at hm
  simpa only [mul_comm] using hm

/-- On the target interval, each truncated square is bounded by the increment
product of a ramp extended by the truncation radius.

**Proof sketch.** For a small increment, both endpoints lie in the ramp's
affine region, so its increment product equals the square. For a large increment,
the truncated square is zero and monotonicity gives nonnegativity. -/
lemma truncatedSquare_le_intervalRamp_increment {a b δ x t : ℝ} (hδ : 0 ≤ δ)
    (hxt : x + t ∈ Set.Icc a b) :
    truncatedSquare δ t ≤
      t * (intervalRamp (a - δ) (b + δ) (x + t) - intervalRamp (a - δ) (b + δ) x) := by
  rw [truncatedSquare_eq]
  split_ifs with ht
  · have ht' := abs_le.mp ht
    rw [intervalRamp_increment_eq_sq
      (show x ∈ Set.Icc (a - δ) (b + δ) from ⟨by linarith [hxt.1], by linarith [hxt.2]⟩)
      (show x + t ∈ Set.Icc (a - δ) (b + δ) from
        ⟨by linarith [hxt.1], by linarith [hxt.2]⟩)]
  · exact intervalRamp_increment_nonneg _ _ _ _

/-- On an interval event, the truncated-square energy is bounded by the sum of
ramp increment products. Off the event this sum is nonnegative. -/
lemma indicator_truncatedSquare_sum_le {ι Ω : Type*} [Fintype ι]
    (X : ι → Ω → ℝ) (W : Ω → ℝ) {a b δ : ℝ} (hδ : 0 ≤ δ) (ω : Ω) :
    {ω | W ω ∈ Set.Icc a b}.indicator (fun ω ↦ ∑ i, truncatedSquare δ (X i ω)) ω ≤
      ∑ i, X i ω * (intervalRamp (a - δ) (b + δ) (W ω) -
        intervalRamp (a - δ) (b + δ) (W ω - X i ω)) := by
  classical
  by_cases hω : W ω ∈ Set.Icc a b
  · simp only [Set.indicator_apply, Set.mem_setOf_eq, if_pos hω]
    apply Finset.sum_le_sum
    intro i _
    simpa only [sub_add_cancel] using
      truncatedSquare_le_intervalRamp_increment hδ
        (show W ω - X i ω + X i ω ∈ Set.Icc a b from by simpa only [sub_add_cancel] using hω)
  · simp only [Set.indicator_apply, Set.mem_setOf_eq, if_neg hω]
    apply Finset.sum_nonneg
    intro i _
    simpa only [sub_add_cancel] using
      intervalRamp_increment_nonneg (a - δ) (b + δ) (W ω - X i ω) (X i ω)

/-- The expected truncated-square energy on an interval event is bounded by
the pairing of an independent centered sum with the extended interval ramp.

**Proof sketch.** Pointwise, ramp increment products dominate the truncated
energy on the event and are nonnegative off it. Integrate and use the
leave-one-out identity to identify their sum with the stated pairing. -/
lemma integral_indicator_truncatedSquare_le_ramp_pairing {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ)
    (hInd : iIndepFun X μ) (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ) :
    let W : Ω → ℝ := fun ω ↦ ∑ i, X i ω
    (∫ ω, {ω | W ω ∈ Set.Icc a b}.indicator
        (fun ω ↦ ∑ i, truncatedSquare δ (X i ω)) ω ∂μ) ≤
      ∫ ω, W ω * intervalRamp (a - δ) (b + δ) (W ω) ∂μ := by
  classical
  let W : Ω → ℝ := fun ω ↦ ∑ i, X i ω
  have hW : Measurable W := Finset.measurable_sum _ (fun i _ ↦ hX i)
  have hwide : a - δ ≤ b + δ := by linarith
  have hRW : MemLp (fun ω ↦ intervalRamp (a - δ) (b + δ) (W ω)) 2 μ :=
    memLp_intervalRamp_comp μ hW hwide 2
  have hD (i : ι) : Integrable (fun ω ↦ X i ω *
      (intervalRamp (a - δ) (b + δ) (W ω) -
        intervalRamp (a - δ) (b + δ) (W ω - X i ω))) μ :=
    (hX2 i).integrable_mul (hRW.sub
      (memLp_intervalRamp_comp μ (hW.sub (hX i)) hwide 2))
  have hQ : MemLp (fun ω ↦ ∑ i, truncatedSquare δ (X i ω)) 2 μ :=
    memLp_finset_sum Finset.univ fun i _ ↦ memLp_truncatedSquare μ (hX i) hδ 2
  calc
    _ ≤ ∫ ω, ∑ i, X i ω * (intervalRamp (a - δ) (b + δ) (W ω) -
        intervalRamp (a - δ) (b + δ) (W ω - X i ω)) ∂μ :=
      integral_mono
        ((hQ.integrable (by norm_num)).indicator (measurableSet_Icc.preimage hW))
        (integrable_finset_sum _ (fun i _ ↦ hD i))
        (indicator_truncatedSquare_sum_le X W hδ)
    _ = ∑ i, ∫ ω, X i ω * (intervalRamp (a - δ) (b + δ) (W ω) -
        intervalRamp (a - δ) (b + δ) (W ω - X i ω)) ∂μ :=
      integral_finset_sum _ (fun i _ ↦ hD i)
    _ = _ := (integral_sum_mul_eq_sum_leave_one_out μ X hInd hX
      (fun i ↦ (hX2 i).integrable (by norm_num)) hMean _
      (lipschitzWith_intervalRamp _ _).continuous.measurable _
      (abs_intervalRamp_le hwide)).symm

/-- Pairing a square-integrable variable with a centered interval ramp is at
most half the interval length times its expected absolute value. -/
lemma integral_mul_intervalRamp_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {W : Ω → ℝ} (hW : Measurable W)
    (hW2 : MemLp W 2 μ) {a b : ℝ} (hab : a ≤ b) :
    (∫ ω, W ω * intervalRamp a b (W ω) ∂μ) ≤
      ((b - a) / 2) * ∫ ω, |W ω| ∂μ := by
  calc
    _ ≤ ∫ ω, ((b - a) / 2) * |W ω| ∂μ :=
      integral_mono (hW2.integrable_mul (memLp_intervalRamp_comp μ hW hab 2))
        (((hW2.integrable (by norm_num)).abs).const_mul _)
        (fun ω ↦ calc
          _ ≤ |W ω * intervalRamp a b (W ω)| := le_abs_self _
          _ = |W ω| * |intervalRamp a b (W ω)| := abs_mul _ _
          _ ≤ |W ω| * ((b - a) / 2) :=
            mul_le_mul_of_nonneg_left (abs_intervalRamp_le hab _) (abs_nonneg _)
          _ = _ := mul_comm _ _)
    _ = _ := integral_const_mul _ _

/-- The second moment of a sum of independent centered real variables equals
the sum of their second moments.

**Proof sketch.** The sum is centered. Its variance is the sum of the coordinate
variances by independence, and each of these variances is a second moment. -/
lemma integral_sq_sum_of_independent_centered {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ)
    (hInd : iIndepFun X μ) (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    (∫ ω, (∑ i, X i ω) ^ 2 ∂μ) = ∑ i, ∫ ω, X i ω ^ 2 ∂μ := by
  classical
  have hW : Measurable (fun ω ↦ ∑ i, X i ω) :=
    Finset.measurable_sum _ (fun i _ ↦ hX i)
  have hWmean : (∫ ω, ∑ i, X i ω ∂μ) = 0 := by
    rw [integral_finset_sum _ (fun i _ ↦ (hX2 i).integrable (by norm_num))]
    simp only [hMean, Finset.sum_const_zero]
  rw [← variance_of_integral_eq_zero hW.aemeasurable hWmean]
  have he : (fun ω ↦ ∑ i, X i ω) = ∑ i, X i := by
    funext ω
    simp only [Finset.sum_apply]
  rw [he, IndepFun.variance_sum (fun i _ ↦ hX2 i)
    (fun i _ j _ hij ↦ hInd.indepFun hij)]
  exact Finset.sum_congr rfl fun i _ ↦ variance_of_integral_eq_zero (hX i).aemeasurable (hMean i)

/-- A normalized sum of independent centered variables with total third
absolute moment at most `β > 0` assigns at most `b-a+8β` probability to `[a,b]`.
The constant is deliberately coarse; no normal approximation theorem is used.

**Proof sketch.** Use a centered ramp on `[a-2β,b+2β]`. Independence and
monotonicity bound its pairing with the sum below by the truncated-square energy
on the interval event. That energy has mean at least one half and expected
centered deviation at most `2β`. The pairing is at most `(b-a)/2+2β`, since the
sum has second moment one. Rearranging gives the claimed interval bound. -/
lemma independent_sum_interval_probability_le {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ)
    (hInd : iIndepFun X μ) (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX3 : ∀ i, Integrable (fun ω ↦ |X i ω| ^ 3) μ)
    (hsecond : (∑ i, ∫ ω, X i ω ^ 2 ∂μ) = 1)
    {β : ℝ} (hβ : 0 < β) (hthird : (∑ i, ∫ ω, |X i ω| ^ 3 ∂μ) ≤ β)
    {a b : ℝ} (hab : a ≤ b) :
    (μ {ω | (∑ i, X i ω) ∈ Set.Icc a b}).toReal ≤ b - a + 8 * β := by
  classical
  let W : Ω → ℝ := fun ω ↦ ∑ i, X i ω
  let Q : Ω → ℝ := fun ω ↦ ∑ i, truncatedSquare (2 * β) (X i ω)
  have hW : Measurable W := Finset.measurable_sum _ (fun i _ ↦ hX i)
  have hW2 : MemLp W 2 μ := memLp_finset_sum _ (fun i _ ↦ hX2 i)
  have hQ2 : MemLp Q 2 μ := memLp_finset_sum _ (fun i _ ↦
    memLp_truncatedSquare μ (hX i) (by positivity) 2)
  have hmom := truncatedSquare_moments μ X hX hX2 hInd hX3 hsecond hβ hthird
  have hlo := integral_indicator_ge_mean_sub_deviation (A := {ω | W ω ∈ Set.Icc a b})
    μ (hQ2.integrable (by norm_num))
    (measurableSet_Icc.preimage hW)
  have hpair := integral_indicator_truncatedSquare_le_ramp_pairing μ X hX hX2 hInd hMean
    hab (show 0 ≤ 2 * β by positivity)
  have hwide : a - 2 * β ≤ b + 2 * β := by linarith
  have hupp := integral_mul_intervalRamp_le μ hW hW2 hwide
  have hnorm := integral_abs_le_sqrt_integral_sq μ hW2
  change (∫ ω, |W ω| ∂μ) ≤ Real.sqrt (∫ ω, (∑ i, X i ω) ^ 2 ∂μ) at hnorm
  rw [integral_sq_sum_of_independent_centered μ X hX hX2 hInd hMean,
    hsecond, Real.sqrt_one] at hnorm
  have hpairUpper : (∫ ω, W ω * intervalRamp (a - 2 * β) (b + 2 * β) (W ω) ∂μ) ≤
      (b - a) / 2 + 2 * β := by
    calc
      _ ≤ ((b + 2 * β - (a - 2 * β)) / 2) * (∫ ω, |W ω| ∂μ) := hupp
      _ ≤ (b + 2 * β - (a - 2 * β)) / 2 :=
        mul_le_of_le_one_right (by linarith) hnorm
      _ = _ := by ring
  have hprob : 0 ≤ (μ {ω | W ω ∈ Set.Icc a b}).toReal := ENNReal.toReal_nonneg
  have hmean := mul_le_mul_of_nonneg_right hmom.1 hprob
  dsimp only at hmom hpair
  change (∫ ω, Q ω ∂μ) * (μ {ω | W ω ∈ Set.Icc a b}).toReal -
      (∫ ω, |Q ω - ∫ t, Q t ∂μ| ∂μ) ≤
      ∫ ω, {ω | W ω ∈ Set.Icc a b}.indicator Q ω ∂μ at hlo
  change (1 / 2 : ℝ) ≤ (∫ ω, Q ω ∂μ) ∧
      (∫ ω, |Q ω - ∫ t, Q t ∂μ| ∂μ) ≤ 2 * β at hmom
  change (∫ ω, {ω | W ω ∈ Set.Icc a b}.indicator Q ω ∂μ) ≤
      (∫ ω, W ω * intervalRamp (a - 2 * β) (b + 2 * β) (W ω) ∂μ) at hpair
  change (μ {ω | W ω ∈ Set.Icc a b}).toReal ≤ b - a + 8 * β
  nlinarith [hmom.2]

/-- If a centered independent sum has second moment `s²` with `s > 0` and
third-moment budget at most `β`, its interval probability is at most
`(b-a)/s + 8β/s³`.

**Proof sketch.** Divide every summand and both interval endpoints by `s`.
The rescaled second moment is one and its third-moment budget is `β/s³`;
apply the normalized concentration estimate. -/
lemma independent_sum_interval_probability_le_scaled {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ)
    (hInd : iIndepFun X μ) (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX3 : ∀ i, Integrable (fun ω ↦ |X i ω| ^ 3) μ)
    {s β : ℝ} (hs : 0 < s)
    (hsecond : (∑ i, ∫ ω, X i ω ^ 2 ∂μ) = s ^ 2)
    (hβ : 0 < β) (hthird : (∑ i, ∫ ω, |X i ω| ^ 3 ∂μ) ≤ β)
    {a b : ℝ} (hab : a ≤ b) :
    (μ {ω | (∑ i, X i ω) ∈ Set.Icc a b}).toReal ≤
      (b - a) / s + 8 * β / s ^ 3 := by
  classical
  let Y : ι → Ω → ℝ := fun i ω ↦ X i ω / s
  have hY : ∀ i, Measurable (Y i) := fun i ↦ (hX i).div_const s
  have hY2 : ∀ i, MemLp (Y i) 2 μ := fun i ↦ by
    simpa only [Y, div_eq_mul_inv] using (hX2 i).mul_const s⁻¹
  have hYi : iIndepFun Y μ := hInd.comp (fun _ x ↦ x / s)
    (fun _ ↦ measurable_id.div_const s)
  have hYm : ∀ i, ∫ ω, Y i ω ∂μ = 0 := by
    intro i
    simp only [Y, integral_div, hMean, zero_div]
  have hY3 : ∀ i, Integrable (fun ω ↦ |Y i ω| ^ 3) μ := by
    intro i
    simpa only [Y, abs_div, abs_of_pos hs, div_pow] using (hX3 i).div_const (s ^ 3)
  have hYsecond : (∑ i, ∫ ω, Y i ω ^ 2 ∂μ) = 1 := by
    simp only [Y, div_pow, integral_div, ← Finset.sum_div, hsecond]
    exact div_self (pow_ne_zero _ hs.ne')
  have hYthird : (∑ i, ∫ ω, |Y i ω| ^ 3 ∂μ) ≤ β / s ^ 3 := by
    simp only [Y, abs_div, abs_of_pos hs, div_pow, integral_div, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right hthird (by positivity)
  have h := independent_sum_interval_probability_le μ Y hY hY2 hYi hYm hY3
    hYsecond (div_pos hβ (pow_pos hs _)) hYthird (div_le_div_of_nonneg_right hab hs.le)
  have he : {ω | (∑ i, Y i ω) ∈ Set.Icc (a / s) (b / s)} =
      {ω | (∑ i, X i ω) ∈ Set.Icc a b} := by
    ext ω
    simp only [Y, ← Finset.sum_div, Set.mem_setOf_eq, Set.mem_Icc,
      div_le_div_iff_of_pos_right hs]
  rw [he] at h
  convert h using 1
  ring

/-- If the total third absolute moment is at most `β ≤ 1/8`, removing one
summand from a normalized independent centered sum leaves interval probability
at most `2(b-a)+64β`.

**Proof sketch.** A single summand has second moment at most one half, using a
truncation radius one half. The remaining sum therefore has second moment at
least one half. Apply the scaled concentration theorem to that sum; its standard
deviation is at least one half and its third-moment budget is still at most `β`. -/
lemma leave_one_out_interval_probability_le {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ)
    (hInd : iIndepFun X μ) (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX3 : ∀ i, Integrable (fun ω ↦ |X i ω| ^ 3) μ)
    (hsecond : (∑ i, ∫ ω, X i ω ^ 2 ∂μ) = 1)
    {β : ℝ} (hβ : 0 < β) (hsmall : β ≤ 1 / 8)
    (hthird : (∑ i, ∫ ω, |X i ω| ^ 3 ∂μ) ≤ β) (i : ι)
    {a b : ℝ} (hab : a ≤ b) :
    (μ {ω | (∑ j, X j ω) - X i ω ∈ Set.Icc a b}).toReal ≤ 2 * (b - a) + 64 * β := by
  classical
  let I := Finset.univ.erase i
  let Y : I → Ω → ℝ := fun j ↦ X j
  have herase (f : ι → ℝ) : (∑ j ∈ I, f j) = (∑ j, f j) - f i := by
    have h := Finset.sum_erase_add (s := Finset.univ) (a := i) (f := f) (Finset.mem_univ i)
    dsimp [I]
    linarith
  have hi3 : (∫ ω, |X i ω| ^ 3 ∂μ) ≤ 1 / 8 := by
    calc
      _ ≤ ∑ j, ∫ ω, |X j ω| ^ 3 ∂μ := Finset.single_le_sum
        (fun j _ ↦ integral_nonneg (fun ω ↦ by positivity)) (Finset.mem_univ i)
      _ ≤ β := hthird
      _ ≤ _ := hsmall
  have hi2 := integral_sq_le_half_of_third_le μ (hX i) (hX2 i) (hX3 i) hi3
  let v : ℝ := ∑ j ∈ I, ∫ ω, X j ω ^ 2 ∂μ
  have hv : 1 / 2 ≤ v := by
    dsimp [v]
    rw [herase, hsecond]
    linarith
  let s : ℝ := Real.sqrt v
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hsHalf : (1 / 2 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
  have hYsecond : (∑ j : I, ∫ ω, Y j ω ^ 2 ∂μ) = s ^ 2 := by
    change (∑ j : I, ∫ ω, X j ω ^ 2 ∂μ) = s ^ 2
    rw [Finset.sum_coe_sort I (fun j ↦ ∫ ω, X j ω ^ 2 ∂μ)]
    exact (Real.sq_sqrt (show 0 ≤ v by linarith)).symm
  have hYthird : (∑ j : I, ∫ ω, |Y j ω| ^ 3 ∂μ) ≤ β := by
    change (∑ j : I, ∫ ω, |X j ω| ^ 3 ∂μ) ≤ β
    rw [Finset.sum_coe_sort I (fun j ↦ ∫ ω, |X j ω| ^ 3 ∂μ)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun j _ _ ↦ integral_nonneg (fun ω ↦ by positivity))).trans hthird
  have hYInd : iIndepFun Y μ := iIndepFun.precomp (g := fun j : I ↦ (j : ι))
    Subtype.val_injective hInd
  have hbound := independent_sum_interval_probability_le_scaled μ Y
    (fun j ↦ hX j) (fun j ↦ hX2 j) hYInd (fun j ↦ hMean j) (fun j ↦ hX3 j)
    hs hYsecond hβ hYthird hab
  have he : {ω | (∑ j : I, Y j ω) ∈ Set.Icc a b} =
      {ω | (∑ j, X j ω) - X i ω ∈ Set.Icc a b} := by
    ext ω
    change ((∑ j : I, X j ω) ∈ Set.Icc a b) ↔ _
    rw [Finset.sum_coe_sort I (fun j ↦ X j ω), herase]
    rfl
  rw [he] at hbound
  have hfirst : (b - a) / s ≤ 2 * (b - a) := by
    apply (div_le_iff₀ hs).2
    nlinarith [sub_nonneg.mpr hab]
  have hcube : (1 / 8 : ℝ) ≤ s ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hsHalf 3
    norm_num at h
    exact h
  have hlast : 8 * β / s ^ 3 ≤ 64 * β := by
    apply (div_le_iff₀ (pow_pos hs 3)).2
    nlinarith
  exact hbound.trans (add_le_add hfirst hlast)

end BooleanAnalysis.ThresholdFunctions
