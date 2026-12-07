/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TCSlib.BooleanAnalysis.GaussianSpace.Profile

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# The Gaussian Stein equation for half-lines

## Main definitions

* `steinIndicator`: the explicit solution for the indicator of a lower half-line.

## Main results

* The solution is positive and continuous, and satisfies the Stein equation
  away from the threshold.

## References

* [CGS11] Louis H. Y. Chen, Larry Goldstein, and Qi-Man Shao,
  *Normal Approximation by Stein's Method*, Springer, 2011,
  Chapter 2, Lemmas 2.2 and 2.3.
-/

open MeasureTheory
open scoped ENNReal

namespace BooleanAnalysis.ThresholdFunctions

open GaussianSpace

/-- The solution of the standard normal Stein equation for the event `x ≤ z`.
It equals `Φ(x)(1-Φ(z))/φ(x)` below the threshold and
`Φ(z)(1-Φ(x))/φ(x)` above it. [CGS11, Lemma 2.2, equation (2.3)] -/
noncomputable def steinIndicator (z x : ℝ) : ℝ :=
  (standardGaussianCDF (min x z) - standardGaussianCDF x * standardGaussianCDF z) /
    standardGaussianPDF x

/-- The Stein solution is the Gaussian lower-half-line covariance divided by
its density. [CGS11, Lemma 2.2, equation (2.3)] -/
lemma steinIndicator_eq (z x : ℝ) :
    steinIndicator z x =
      (standardGaussianCDF (min x z) - standardGaussianCDF x * standardGaussianCDF z) /
        standardGaussianPDF x := rfl

/-- Below the threshold, the Stein solution is `Φ(x)(1-Φ(z))/φ(x)`.
[CGS11, Lemma 2.2, equation (2.3)] -/
lemma steinIndicator_of_le {z x : ℝ} (h : x ≤ z) :
    steinIndicator z x =
      standardGaussianCDF x * (1 - standardGaussianCDF z) / standardGaussianPDF x := by
  rw [steinIndicator_eq, min_eq_left h]
  ring

/-- Above the threshold, the Stein solution is `Φ(z)(1-Φ(x))/φ(x)`.
[CGS11, Lemma 2.2, equation (2.3)] -/
lemma steinIndicator_of_ge {z x : ℝ} (h : z ≤ x) :
    steinIndicator z x =
      standardGaussianCDF z * (1 - standardGaussianCDF x) / standardGaussianPDF x := by
  rw [steinIndicator_eq, min_eq_right h]
  ring

/-- The half-line Stein solution is positive everywhere. [CGS11, Lemma 2.3] -/
lemma steinIndicator_pos (z x : ℝ) : 0 < steinIndicator z x := by
  rcases le_total x z with h | h
  · rw [steinIndicator_of_le h]
    exact div_pos (mul_pos (standardGaussianCDF_pos _) (sub_pos.mpr
      (standardGaussianCDF_lt_one _))) (standardGaussianPDF_pos _)
  · rw [steinIndicator_of_ge h]
    exact div_pos (mul_pos (standardGaussianCDF_pos _) (sub_pos.mpr
      (standardGaussianCDF_lt_one _))) (standardGaussianPDF_pos _)

/-- The half-line Stein solution is continuous, including at its threshold.
[CGS11, Lemma 2.2] -/
lemma continuous_steinIndicator (z : ℝ) : Continuous (steinIndicator z) := by
  change Continuous (fun x ↦
    (standardGaussianCDF (min x z) - standardGaussianCDF x * standardGaussianCDF z) /
      standardGaussianPDF x)
  exact ((continuous_standardGaussianCDF.comp (continuous_id.min continuous_const)).sub
    (continuous_standardGaussianCDF.mul continuous_const)).div
      continuous_standardGaussianPDF (fun x ↦ (standardGaussianPDF_pos x).ne')

/-- Below the threshold, the derivative of the Stein solution is
`x f(x) + 1 - Φ(z)`. [CGS11, Lemma 2.2, equation (2.2)]

**Proof sketch.** Differentiate the quotient using `Φ'=φ` and `φ'=-xφ`.
In a neighborhood strictly below the threshold its lower-branch formula applies. -/
lemma hasDerivAt_steinIndicator_of_lt {z x : ℝ} (h : x < z) :
    HasDerivAt (steinIndicator z)
      (x * steinIndicator z x + 1 - standardGaussianCDF z) x := by
  have hd := ((hasDerivAt_standardGaussianCDF x).mul_const
    (1 - standardGaussianCDF z)).div (hasDerivAt_standardGaussianPDF x)
      (standardGaussianPDF_pos x).ne'
  have he : steinIndicator z =ᶠ[nhds x]
      (fun t ↦ standardGaussianCDF t * (1 - standardGaussianCDF z) /
        standardGaussianPDF t) := by
    filter_upwards [eventually_lt_nhds h] with t ht
    exact steinIndicator_of_le ht.le
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  rw [steinIndicator_of_le h.le]
  field_simp [(standardGaussianPDF_pos x).ne']; ring

/-- Above the threshold, the derivative of the Stein solution is
`x f(x) - Φ(z)`. [CGS11, Lemma 2.2, equation (2.2)]

**Proof sketch.** Differentiate the upper-branch quotient using the same Gaussian
cdf and density derivative identities. -/
lemma hasDerivAt_steinIndicator_of_gt {z x : ℝ} (h : z < x) :
    HasDerivAt (steinIndicator z)
      (x * steinIndicator z x - standardGaussianCDF z) x := by
  have hd := (((hasDerivAt_standardGaussianCDF x).const_sub 1).const_mul
    (standardGaussianCDF z)).div (hasDerivAt_standardGaussianPDF x)
      (standardGaussianPDF_pos x).ne'
  have he : steinIndicator z =ᶠ[nhds x]
      (fun t ↦ standardGaussianCDF z * (1 - standardGaussianCDF t) /
        standardGaussianPDF t) := by
    filter_upwards [eventually_gt_nhds h] with t ht
    exact steinIndicator_of_ge ht.le
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  rw [steinIndicator_of_ge h.le]
  field_simp [(standardGaussianPDF_pos x).ne']; ring

/-- The half-line Stein solution is bounded by the Gaussian Bernoulli variance
at its argument divided by the density. [CGS11, Lemma 2.3]

**Proof sketch.** On either side of the threshold, monotonicity of the Gaussian
cdf bounds the threshold-dependent factor by its value at the argument. -/
lemma steinIndicator_le_variance_div (z x : ℝ) :
    steinIndicator z x ≤
      standardGaussianCDF x * (1 - standardGaussianCDF x) / standardGaussianPDF x := by
  rcases le_total x z with h | h
  · rw [steinIndicator_of_le h]
    apply div_le_div_of_nonneg_right _ (standardGaussianPDF_pos x).le
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (standardGaussianCDF_strictMono.monotone h) 1)
      (standardGaussianCDF_pos x).le
  · rw [steinIndicator_of_ge h]
    apply div_le_div_of_nonneg_right _ (standardGaussianPDF_pos x).le
    exact mul_le_mul_of_nonneg_right (standardGaussianCDF_strictMono.monotone h)
      (sub_pos.mpr (standardGaussianCDF_lt_one x)).le

/-- Multiplication by the argument leaves the Stein solution bounded by one.
[CGS11, Lemma 2.3, equation (2.7)]

**Proof sketch.** The variance bound reduces the claim to the Mills upper bound for the lower tail
when the argument is negative. Reflection gives the corresponding upper-tail
bound for a positive argument. The argument zero is immediate. -/
lemma abs_mul_steinIndicator_le_one (z x : ℝ) : |x * steinIndicator z x| ≤ 1 := by
  rw [abs_mul, abs_of_pos (steinIndicator_pos z x)]
  have hv := steinIndicator_le_variance_div z x
  have hF := (standardGaussianCDF_pos x).le
  have hFc := (sub_pos.mpr (standardGaussianCDF_lt_one x)).le
  have hp := standardGaussianPDF_pos x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx]
    have hm := (le_div_iff₀ (neg_pos.mpr hx)).mp (standardGaussianCDF_le_mills hx)
    have hproduct : (-x) * (standardGaussianCDF x * (1 - standardGaussianCDF x)) ≤
        standardGaussianPDF x := by
      calc
        _ = ((-x) * standardGaussianCDF x) * (1 - standardGaussianCDF x) := by ring
        _ ≤ standardGaussianPDF x * (1 - standardGaussianCDF x) :=
          mul_le_mul_of_nonneg_right (by nlinarith [hm]) hFc
        _ ≤ standardGaussianPDF x := mul_le_of_le_one_right hp.le (by linarith)
    calc
      _ ≤ (-x) * (standardGaussianCDF x * (1 - standardGaussianCDF x) /
          standardGaussianPDF x) := mul_le_mul_of_nonneg_left hv (neg_pos.mpr hx).le
      _ ≤ 1 := by rw [← mul_div_assoc, div_le_one hp]; exact hproduct
  · simp
  · rw [abs_of_pos hx]
    have hm := standardGaussianCDF_le_mills (neg_neg_of_pos hx)
    rw [standardGaussianCDF_neg, standardGaussianPDF_neg, neg_neg] at hm
    have hm' := (le_div_iff₀ hx).mp hm
    have hproduct : x * (standardGaussianCDF x * (1 - standardGaussianCDF x)) ≤
        standardGaussianPDF x := by
      calc
        _ = (x * (1 - standardGaussianCDF x)) * standardGaussianCDF x := by ring
        _ ≤ standardGaussianPDF x * standardGaussianCDF x :=
          mul_le_mul_of_nonneg_right (by nlinarith [hm']) hF
        _ ≤ standardGaussianPDF x :=
          mul_le_of_le_one_right hp.le (standardGaussianCDF_lt_one x).le
    calc
      _ ≤ x * (standardGaussianCDF x * (1 - standardGaussianCDF x) /
          standardGaussianPDF x) := mul_le_mul_of_nonneg_left hv hx.le
      _ ≤ 1 := by rw [← mul_div_assoc, div_le_one hp]; exact hproduct

/-- The selected derivative value for the half-line Stein solution. It equals
the actual derivative away from the threshold, and chooses the lower-branch
value at the threshold, even when the input law has an atom there.
[CGS11, Lemma 2.2, equation (2.2)] -/
noncomputable def steinIndicatorSlope (z x : ℝ) : ℝ :=
  x * steinIndicator z x + (if x ≤ z then 1 else 0) - standardGaussianCDF z

/-- The selected Stein slope satisfies the half-line Stein equation at every
argument, including the threshold. [CGS11, Lemma 2.2, equation (2.2)] -/
lemma steinIndicatorSlope_eq (z x : ℝ) :
    steinIndicatorSlope z x =
      x * steinIndicator z x + (if x ≤ z then 1 else 0) - standardGaussianCDF z := rfl

/-- Away from the threshold the Stein slope is the actual derivative.
[CGS11, Lemma 2.2, equation (2.2)] -/
lemma hasDerivAt_steinIndicator {z x : ℝ} (h : x ≠ z) :
    HasDerivAt (steinIndicator z) (steinIndicatorSlope z x) x := by
  rcases lt_or_gt_of_ne h with hx | hx
  · simpa only [steinIndicatorSlope_eq, if_pos hx.le] using
      hasDerivAt_steinIndicator_of_lt hx
  · simpa only [steinIndicatorSlope_eq, if_neg (not_le.mpr hx), add_zero] using
      hasDerivAt_steinIndicator_of_gt hx

/-- The selected slope of the half-line Stein solution is bounded in absolute
value by two. [CGS11, discussion after Lemma 2.3]
This coarse constant suffices for a universal Berry--Esseen bound.

**Proof sketch.** The product of argument and solution is bounded by one,
and the centered indicator is also bounded by one. -/
lemma abs_steinIndicatorSlope_le_two (z x : ℝ) : |steinIndicatorSlope z x| ≤ 2 := by
  have hcenter : |(if x ≤ z then (1 : ℝ) else 0) - standardGaussianCDF z| ≤ 1 := by
    split_ifs <;> rw [abs_le] <;>
      constructor <;> linarith [(standardGaussianCDF_pos z), (standardGaussianCDF_lt_one z)]
  rw [steinIndicatorSlope_eq, add_sub_assoc]
  exact (abs_add_le _ _).trans (by linarith [abs_mul_steinIndicator_le_one z x])

/-- On an interval lying on one side of the threshold, the slope bound gives
the corresponding bound on increments. -/
private lemma abs_steinIndicator_sub_le_of_interval (z : ℝ) {a b : ℝ}
    (hab : a ≤ b) (hz : z ≤ a ∨ b ≤ z) :
    |steinIndicator z b - steinIndicator z a| ≤ 2 * (b - a) := by
  obtain rfl | hab := hab.eq_or_lt
  · simp
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (steinIndicator z)
    (steinIndicatorSlope z) hab (continuous_steinIndicator z).continuousOn
    (fun x hx ↦ hasDerivAt_steinIndicator (by rcases hz with hz | hz <;> linarith [hx.1, hx.2]))
  have hbound := abs_steinIndicatorSlope_le_two z c
  rw [he, abs_div, abs_of_pos (sub_pos.mpr hab)] at hbound
  exact (div_le_iff₀ (sub_pos.mpr hab)).mp hbound

/-- The half-line Stein solution is globally two-Lipschitz.
[CGS11, discussion after Lemma 2.3]

**Proof sketch.** Apply the mean value theorem on intervals that stay on one
side of the threshold. Split an interval crossing the threshold there and add
the two increment bounds. Continuity includes the split point. -/
lemma lipschitzWith_steinIndicator (z : ℝ) : LipschitzWith 2 (steinIndicator z) := by
  rw [lipschitzWith_iff_dist_le_mul]
  have hordered (a b : ℝ) (hab : a ≤ b) :
      |steinIndicator z b - steinIndicator z a| ≤ 2 * |b - a| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    by_cases haz : z ≤ a
    · exact abs_steinIndicator_sub_le_of_interval z hab (Or.inl haz)
    by_cases hbz : b ≤ z
    · exact abs_steinIndicator_sub_le_of_interval z hab (Or.inr hbz)
    have hleft := abs_steinIndicator_sub_le_of_interval z (le_of_not_ge haz) (Or.inr le_rfl)
    have hright := abs_steinIndicator_sub_le_of_interval z (le_of_not_ge hbz) (Or.inl le_rfl)
    calc
      _ ≤ |steinIndicator z b - steinIndicator z z| +
          |steinIndicator z z - steinIndicator z a| := abs_sub_le _ _ _
      _ ≤ 2 * (b - a) := by linarith
  intro a b
  simp only [NNReal.coe_ofNat, Real.dist_eq]
  rcases le_total a b with hab | hba
  · simpa only [abs_sub_comm] using hordered a b hab
  · exact hordered b a hba

/-- The half-line Stein solutions share a finite bound independent of both the
threshold and the argument. [CGS11, Lemma 2.3]
The coarse constant `2 + 1/φ(0)` avoids needing the sharp Gaussian tail constant.

**Proof sketch.** At zero the covariance formula bounds the solution by
`1/φ(0)`. Lipschitz continuity controls arguments of absolute value at most one;
outside that interval the bound on the product with the argument applies. -/
lemma steinIndicator_le_uniform (z x : ℝ) :
    steinIndicator z x ≤ 2 + (standardGaussianPDF 0)⁻¹ := by
  have h0 : steinIndicator z 0 ≤ (standardGaussianPDF 0)⁻¹ := by
    calc
      _ ≤ standardGaussianCDF 0 * (1 - standardGaussianCDF 0) /
          standardGaussianPDF 0 := steinIndicator_le_variance_div z 0
      _ ≤ 1 / standardGaussianPDF 0 := by
        apply div_le_div_of_nonneg_right _ (standardGaussianPDF_pos 0).le
        have hlo := standardGaussianCDF_pos 0
        have hhi := standardGaussianCDF_lt_one 0
        nlinarith [sq_nonneg (standardGaussianCDF 0)]
      _ = _ := one_div _
  by_cases hx : |x| ≤ 1
  · have hinc := (lipschitzWith_steinIndicator z).dist_le_mul x 0
    simp only [Real.dist_eq, sub_zero, NNReal.coe_ofNat] at hinc
    linarith [le_abs_self (steinIndicator z x - steinIndicator z 0)]
  · have hprod := abs_mul_steinIndicator_le_one z x
    rw [abs_mul, abs_of_pos (steinIndicator_pos z x)] at hprod
    have hi := inv_pos.mpr (standardGaussianPDF_pos 0)
    nlinarith [steinIndicator_pos z x, lt_of_not_ge hx]

/-- The product of the argument and the Stein solution has increments bounded
by a linear function of the argument times the increment size.
[CGS11, Lemma 2.3, equation (2.10)]
This version uses the coarse two-Lipschitz and uniform bounds.

**Proof sketch.** Write the increment as the old argument times the increment
of the solution, plus the argument increment times the new solution value.
Apply the Lipschitz and uniform bounds to the two terms. -/
lemma abs_mul_steinIndicator_sub_le (z x t : ℝ) :
    |(x + t) * steinIndicator z (x + t) - x * steinIndicator z x| ≤
      (2 * |x| + (2 + (standardGaussianPDF 0)⁻¹)) * |t| := by
  have hinc := (lipschitzWith_steinIndicator z).dist_le_mul (x + t) x
  simp only [Real.dist_eq, add_sub_cancel_left, NNReal.coe_ofNat] at hinc
  calc
    _ = |x * (steinIndicator z (x + t) - steinIndicator z x) +
        t * steinIndicator z (x + t)| := by congr 1; ring
    _ ≤ |x * (steinIndicator z (x + t) - steinIndicator z x)| +
        |t * steinIndicator z (x + t)| := abs_add_le _ _
    _ = |x| * |steinIndicator z (x + t) - steinIndicator z x| +
        |t| * steinIndicator z (x + t) := by
      rw [abs_mul, abs_mul, abs_of_pos (steinIndicator_pos z (x + t))]
    _ ≤ |x| * (2 * |t|) + |t| * (2 + (standardGaussianPDF 0)⁻¹) :=
      add_le_add (mul_le_mul_of_nonneg_left hinc (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (steinIndicator_le_uniform z (x + t)) (abs_nonneg _))
    _ = _ := by ring

/-- The selected Stein slope is measurable, including its single jump at the
threshold. -/
lemma measurable_steinIndicatorSlope (z : ℝ) : Measurable (steinIndicatorSlope z) := by
  change Measurable (fun x ↦ x * steinIndicator z x +
    (if x ≤ z then (1 : ℝ) else 0) - standardGaussianCDF z)
  exact ((measurable_id.mul (continuous_steinIndicator z).measurable).add
    (measurable_const.ite measurableSet_Iic measurable_const)).sub measurable_const

/-- The selected Stein slope is integrable on every finite interval. -/
lemma intervalIntegrable_steinIndicatorSlope (z a b : ℝ) :
    IntervalIntegrable (steinIndicatorSlope z) MeasureTheory.volume a b := by
  apply (show IntervalIntegrable (fun _ : ℝ ↦ (2 : ℝ)) MeasureTheory.volume a b from
    intervalIntegrable_const).mono_fun'
      (measurable_steinIndicatorSlope z).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs] using abs_steinIndicatorSlope_le_two z x

/-- Integration of the selected slope recovers increments of the Stein solution
on an interval lying on one side of the threshold. -/
private lemma integral_steinIndicatorSlope_of_interval (z : ℝ) {a b : ℝ}
    (hab : a ≤ b) (hz : z ≤ a ∨ b ≤ z) :
    ∫ t in a..b, steinIndicatorSlope z t = steinIndicator z b - steinIndicator z a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (continuous_steinIndicator z).continuousOn
    (fun x hx ↦ hasDerivAt_steinIndicator (by rcases hz with hz | hz <;> linarith [hx.1, hx.2]))
    (intervalIntegrable_steinIndicatorSlope z a b)

/-- Integrating the selected Stein slope over a finite interval gives the
increment of the Stein solution, even when the interval crosses its threshold.
[CGS11, Lemma 2.2, equation (2.2)]

**Proof sketch.** On either side of the threshold, apply the fundamental theorem
of calculus. If the interval crosses the threshold, split the integral there;
the two solution values at the split point cancel by continuity. Reverse an
interval with decreasing endpoints. -/
lemma integral_steinIndicatorSlope (z a b : ℝ) :
    ∫ t in a..b, steinIndicatorSlope z t = steinIndicator z b - steinIndicator z a := by
  have hordered (a b : ℝ) (hab : a ≤ b) :
      ∫ t in a..b, steinIndicatorSlope z t = steinIndicator z b - steinIndicator z a := by
    by_cases haz : z ≤ a
    · exact integral_steinIndicatorSlope_of_interval z hab (Or.inl haz)
    by_cases hbz : b ≤ z
    · exact integral_steinIndicatorSlope_of_interval z hab (Or.inr hbz)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_steinIndicatorSlope z a z)
      (intervalIntegrable_steinIndicatorSlope z z b),
      integral_steinIndicatorSlope_of_interval z (le_of_not_ge haz) (Or.inr le_rfl),
      integral_steinIndicatorSlope_of_interval z (le_of_not_ge hbz) (Or.inl le_rfl)]
    ring
  rcases le_total a b with hab | hba
  · exact hordered a b hab
  · rw [intervalIntegral.integral_symm, hordered b a hba]
    ring

/-- The Stein solution composed with any measurable random variable has every
integrability exponent on a finite measure space, by its uniform bound. -/
lemma memLp_steinIndicator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (z : ℝ) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ steinIndicator z (X ω)) p μ := by
  apply MemLp.of_bound ((continuous_steinIndicator z).measurable.comp hX).aestronglyMeasurable
    (2 + (standardGaussianPDF 0)⁻¹)
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (steinIndicator_pos z (X ω))]
    exact steinIndicator_le_uniform z (X ω)

/-- The selected Stein slope composed with any measurable random variable has
every integrability exponent on a finite measure space. -/
lemma memLp_steinIndicatorSlope {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (z : ℝ) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ steinIndicatorSlope z (X ω)) p μ := by
  apply MemLp.of_bound ((measurable_steinIndicatorSlope z).comp hX).aestronglyMeasurable 2
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]
    exact abs_steinIndicatorSlope_le_two z (X ω)

/-- The expected residual in the half-line Stein equation is exactly the CDF
error for any measurable random variable. [CGS11, equations (2.2)--(2.3)]
No moment assumption is needed for the residual itself, because the terms
cancel pointwise.

**Proof sketch.** Substitute the defining slope equation. The residual becomes
a centered indicator, whose integral is the event probability minus the
Gaussian cdf. The slope at the threshold uses the closed-half-line convention. -/
lemma integral_steinIndicator_residual {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (z : ℝ) :
    (∫ ω, steinIndicatorSlope z (X ω) - X ω * steinIndicator z (X ω) ∂μ) =
      (μ {ω | X ω ≤ z}).toReal - standardGaussianCDF z := by
  have hm : MeasurableSet {ω | X ω ≤ z} := measurableSet_le hX measurable_const
  have hpoint (ω : Ω) :
      steinIndicatorSlope z (X ω) - X ω * steinIndicator z (X ω) =
        Set.indicator {ω | X ω ≤ z} (fun _ ↦ (1 : ℝ)) ω - standardGaussianCDF z := by
    rw [steinIndicatorSlope_eq]
    by_cases hx : X ω ≤ z <;> simp only [Set.indicator_apply, Set.mem_setOf_eq,
      hx, if_true, if_false] <;> ring
  simp_rw [hpoint]
  rw [integral_sub ((integrable_const (1 : ℝ)).indicator hm) (integrable_const _),
    integral_indicator_const (1 : ℝ) hm, integral_const, measureReal_univ_eq_one, one_smul, smul_eq_mul, mul_one]
  rfl

end BooleanAnalysis.ThresholdFunctions
