/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.Stein
set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# The absolute-value Stein equation

## Main definitions

* `gaussianUpperMillsRatio`: the upper Gaussian tail divided by its density.
* `absoluteStein`: the solution of the centered absolute-value Stein equation.
* `absoluteSteinSlope`: its continuous derivative.
* `absoluteSteinSlopeConstant`: an explicit coarse Lipschitz constant.

## Main results

* `hasDerivAt_absoluteStein` and `absoluteStein_equation`: the solution has
  derivative satisfying `f'(x) - x f(x) = |x| - 2φ(0)` everywhere.
* `abs_absoluteStein_le`: the solution is uniformly bounded.
* `lipschitzWith_absoluteSteinSlope`: the derivative is globally Lipschitz.

The coarse constants allow a linear third-moment normal approximation bound
for absolute expectations without a nonuniform Berry--Esseen theorem.

## References

* [CGS11] Louis H. Y. Chen, Larry Goldstein, and Qi-Man Shao,
  *Normal Approximation by Stein's Method*, Springer, 2011,
  Chapter 2, §2.1 (the normal Stein equation and Lipschitz test functions).
* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*,
  Cambridge University Press, 2014, §5.4 (Gaussian tail estimates).
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace BooleanAnalysis.ThresholdFunctions
/-- The upper Gaussian Mills ratio is `(1 - Φ(x)) / φ(x)`. [OD14, §5.4] -/
noncomputable def gaussianUpperMillsRatio (x : ℝ) : ℝ :=
  (1 - standardGaussianCDF x) / standardGaussianPDF x
/-- The upper Mills ratio equals the complementary Gaussian cdf divided by the density. -/
lemma gaussianUpperMillsRatio_eq (x : ℝ) :
    gaussianUpperMillsRatio x = (1 - standardGaussianCDF x) / standardGaussianPDF x := rfl
/-- The upper Gaussian Mills ratio is continuous everywhere. -/
lemma continuous_gaussianUpperMillsRatio : Continuous gaussianUpperMillsRatio :=
  (continuous_const.sub continuous_standardGaussianCDF).div
    continuous_standardGaussianPDF (fun x => (standardGaussianPDF_pos x).ne')
/-- The upper Gaussian Mills ratio is positive everywhere. -/
lemma gaussianUpperMillsRatio_pos (x : ℝ) : 0 < gaussianUpperMillsRatio x :=
  div_pos (sub_pos.mpr (standardGaussianCDF_lt_one x)) (standardGaussianPDF_pos x)
/-- The upper Mills ratio has derivative `x * R(x) - 1`. [OD14, §5.4] -/
lemma hasDerivAt_gaussianUpperMillsRatio (x : ℝ) :
    HasDerivAt gaussianUpperMillsRatio (x * gaussianUpperMillsRatio x - 1) x := by
  have h := ((hasDerivAt_standardGaussianCDF x).const_sub 1).div
    (hasDerivAt_standardGaussianPDF x) (standardGaussianPDF_pos x).ne'
  apply h.congr_deriv
  rw [gaussianUpperMillsRatio_eq]
  field_simp [(standardGaussianPDF_pos x).ne']
  ring
/-- On the nonnegative half-line the upper Mills ratio is at most
`2 * (2 + φ(0)⁻¹)`, by the uniform half-line Stein bound. -/
lemma gaussianUpperMillsRatio_le_uniform {x : ℝ} (hx : 0 ≤ x) :
    gaussianUpperMillsRatio x ≤ 2 * (2 + (standardGaussianPDF 0)⁻¹) := by
  have hzero := standardGaussianCDF_neg 0
  norm_num only [neg_zero] at hzero
  have hc : standardGaussianCDF 0 = 1 / 2 := by linarith
  have h := steinIndicator_le_uniform 0 x
  rw [steinIndicator_of_ge hx, hc] at h
  rw [gaussianUpperMillsRatio_eq]
  calc
    _ = 2 * ((1 / 2 : ℝ) * (1 - standardGaussianCDF x) / standardGaussianPDF x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
/-- At a positive argument the upper Mills ratio is at most its reciprocal.
[OD14, §5.4, Mills-ratio bounds] -/
lemma gaussianUpperMillsRatio_le_inv {x : ℝ} (hx : 0 < x) :
    gaussianUpperMillsRatio x ≤ x⁻¹ := by
  have h := standardGaussianCDF_le_mills (neg_neg_of_pos hx)
  rw [standardGaussianCDF_neg, standardGaussianPDF_neg, neg_neg] at h
  rw [gaussianUpperMillsRatio_eq, div_le_iff₀ (standardGaussianPDF_pos _)]
  calc
    _ ≤ standardGaussianPDF x / x := h
    _ = x⁻¹ * standardGaussianPDF x := by ring
/-- At a positive argument the upper Mills ratio is at least the reciprocal
minus the reciprocal cube. [OD14, §5.4, Mills-ratio bounds] -/
lemma inv_sub_inv_cube_le_gaussianUpperMillsRatio {x : ℝ} (hx : 0 < x) :
    x⁻¹ - (x ^ 3)⁻¹ ≤ gaussianUpperMillsRatio x := by
  have h := mills_le_standardGaussianCDF (neg_neg_of_pos hx)
  rw [millsF_eq, standardGaussianPDF_neg, standardGaussianCDF_neg] at h
  rw [gaussianUpperMillsRatio_eq, le_div_iff₀ (standardGaussianPDF_pos _)]
  convert h using 1
  ring_nf

/-- The bounded Stein solution for the centered absolute value is
`2φ(0) R(x)-1` for nonnegative arguments, extended oddly to negative arguments.
[CGS11, §2.1], specialized to the absolute-value test function. -/
noncomputable def absoluteStein (x : ℝ) : ℝ :=
  if 0 ≤ x then (2 * standardGaussianPDF 0) * gaussianUpperMillsRatio x - 1
  else 1 - (2 * standardGaussianPDF 0) * gaussianUpperMillsRatio (-x)
/-- The absolute-value Stein solution equals its two upper-Mills branch formulas. -/
lemma absoluteStein_eq (x : ℝ) :
    absoluteStein x =
      if 0 ≤ x then (2 * standardGaussianPDF 0) * gaussianUpperMillsRatio x - 1
      else 1 - (2 * standardGaussianPDF 0) * gaussianUpperMillsRatio (-x) := rfl
/-- At a nonnegative argument, the absolute-value Stein solution is
`2φ(0) R(x)-1`. -/
lemma absoluteStein_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    absoluteStein x = (2 * standardGaussianPDF 0) * gaussianUpperMillsRatio x - 1 := by
  rw [absoluteStein_eq, if_pos hx]
/-- At a nonpositive argument, the absolute-value Stein solution is
`1-2φ(0) R(-x)`; this also holds at zero. -/
lemma absoluteStein_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    absoluteStein x = 1 - (2 * standardGaussianPDF 0) * gaussianUpperMillsRatio (-x) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [absoluteStein_eq, if_pos le_rfl, neg_zero, gaussianUpperMillsRatio_eq]
    have hzero := standardGaussianCDF_neg 0
    norm_num only [neg_zero] at hzero
    have hc : standardGaussianCDF 0 = 1 / 2 := by linarith
    rw [hc]
    field_simp [(standardGaussianPDF_pos 0).ne']
    ring
  · rw [absoluteStein_eq, if_neg (not_le.mpr hx)]
/-- The absolute-value Stein solution vanishes at zero. -/
lemma absoluteStein_zero : absoluteStein 0 = 0 := by
  have h := absoluteStein_of_nonpos (x := 0) le_rfl
  rw [neg_zero] at h
  rw [absoluteStein_of_nonneg le_rfl] at h ⊢
  linarith
/-- The continuous derivative of the absolute-value Stein solution is
`2φ(0) * (|x| R(|x|)-1)`. [CGS11, §2.1] -/
noncomputable def absoluteSteinSlope (x : ℝ) : ℝ :=
  (2 * standardGaussianPDF 0) * (|x| * gaussianUpperMillsRatio |x| - 1)
/-- The absolute-value Stein slope equals its even upper-Mills formula. -/
lemma absoluteSteinSlope_eq (x : ℝ) :
    absoluteSteinSlope x =
      (2 * standardGaussianPDF 0) * (|x| * gaussianUpperMillsRatio |x| - 1) := rfl
/-- The absolute-value Stein slope is continuous, including at zero. -/
lemma continuous_absoluteSteinSlope : Continuous absoluteSteinSlope := by
  change Continuous (fun x => (2 * standardGaussianPDF 0) *
    (|x| * gaussianUpperMillsRatio |x| - 1))
  exact continuous_const.mul ((continuous_abs.mul
    (continuous_gaussianUpperMillsRatio.comp continuous_abs)).sub continuous_const)

/-- The absolute-value Stein slope is the derivative of its solution at every real argument.
[CGS11, §2.1]

**Proof sketch.** Differentiate the upper-Mills formula on each side of zero.
At zero the branch values and their derivatives agree. Combine the one-sided
derivatives to obtain the derivative there. -/
lemma hasDerivAt_absoluteStein (x : ℝ) :
    HasDerivAt absoluteStein (absoluteSteinSlope x) x := by
  let m := 2 * standardGaussianPDF 0
  have hr (x : ℝ) : HasDerivAt
      (fun y => m * gaussianUpperMillsRatio y - 1)
      (m * (x * gaussianUpperMillsRatio x - 1)) x :=
    ((hasDerivAt_gaussianUpperMillsRatio x).const_mul m).sub_const 1
  have hl (x : ℝ) : HasDerivAt
      (fun y => 1 - m * gaussianUpperMillsRatio (-y))
      (m * ((-x) * gaussianUpperMillsRatio (-x) - 1)) x := by
    convert (((hasDerivAt_gaussianUpperMillsRatio (-x)).comp x
      (hasDerivAt_id x).neg).const_mul m).const_sub 1 using 1
    ring
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have he : absoluteStein =ᶠ[nhds x] (fun y => 1 - m * gaussianUpperMillsRatio (-y)) := by
      filter_upwards [eventually_lt_nhds hx] with y hy
      exact absoluteStein_of_nonpos hy.le
    simpa only [absoluteSteinSlope_eq, abs_of_neg hx] using (hl x).congr_of_eventuallyEq he
  · have hright : HasDerivWithinAt absoluteStein (-m) (Set.Ici 0) 0 := by
      have h := (hr 0).congr_deriv (show m * (0 * gaussianUpperMillsRatio 0 - 1) = -m by ring)
      exact h.hasDerivWithinAt.congr_of_mem (fun y hy => absoluteStein_of_nonneg hy) (by simp)
    have hleft : HasDerivWithinAt absoluteStein (-m) (Set.Iic 0) 0 := by
      have h := (hl 0).congr_deriv (show m * ((-0) * gaussianUpperMillsRatio (-0) - 1) = -m by ring)
      exact h.hasDerivWithinAt.congr_of_mem (fun y hy => absoluteStein_of_nonpos hy) (by simp)
    have h := (hleft.union hright).hasDerivAt (by
      filter_upwards [] with y
      exact le_total y 0)
    simpa only [absoluteSteinSlope_eq, abs_zero, zero_mul, zero_sub, mul_neg, mul_one] using h
  · have he : absoluteStein =ᶠ[nhds x] (fun y => m * gaussianUpperMillsRatio y - 1) := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact absoluteStein_of_nonneg hy.le
    simpa only [absoluteSteinSlope_eq, abs_of_pos hx] using (hr x).congr_of_eventuallyEq he

/-- The absolute-value Stein solution satisfies
`f'(x) - x f(x) = |x| - 2φ(0)` everywhere. [CGS11, §2.1] -/
lemma absoluteStein_equation (x : ℝ) :
    absoluteSteinSlope x - x * absoluteStein x = |x| - 2 * standardGaussianPDF 0 := by
  rw [absoluteSteinSlope_eq]
  rcases le_total 0 x with hx | hx
  · rw [absoluteStein_of_nonneg hx, abs_of_nonneg hx]
    ring
  · rw [absoluteStein_of_nonpos hx, abs_of_nonpos hx]
    ring

/-- The absolute-value Stein solution is bounded by
`1 + 4φ(0) * (2 + φ(0)⁻¹)`. This coarse uniform constant suffices for integrability. -/
lemma abs_absoluteStein_le (x : ℝ) :
    |absoluteStein x| ≤
      1 + 4 * standardGaussianPDF 0 * (2 + (standardGaussianPDF 0)⁻¹) := by
  have hm := standardGaussianPDF_pos 0
  rcases le_total 0 x with hx | hx
  · rw [absoluteStein_of_nonneg hx, abs_le]
    have hr := gaussianUpperMillsRatio_pos x
    have hu := gaussianUpperMillsRatio_le_uniform hx
    constructor <;> nlinarith
  · rw [absoluteStein_of_nonpos hx, abs_le]
    have hr := gaussianUpperMillsRatio_pos (-x)
    have hu := gaussianUpperMillsRatio_le_uniform (neg_nonneg.mpr hx)
    constructor <;> nlinarith

/-- On the nonnegative half-line, `|(1+x²) R(x)-x|` has the uniform
bound `4 * (2 + φ(0)⁻¹) + 1`.

**Proof sketch.** Up to one, use the uniform Mills bound and `x² ≤ 1`.
Above one, the upper and lower Mills estimates bound the expression between
`-1/x³` and `1/x`, both of absolute value at most one. -/
lemma abs_gaussianUpperMillsRatio_second_factor_le {x : ℝ} (hx : 0 ≤ x) :
    |(1 + x ^ 2) * gaussianUpperMillsRatio x - x| ≤
      4 * (2 + (standardGaussianPDF 0)⁻¹) + 1 := by
  let B := 2 + (standardGaussianPDF 0)⁻¹
  have hB : 0 ≤ B := by
    have := (standardGaussianPDF_pos 0).le
    dsimp only [B]
    positivity
  have hr := (gaussianUpperMillsRatio_pos x).le
  by_cases hx1 : x ≤ 1
  · have hu := gaussianUpperMillsRatio_le_uniform hx
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  · have hx1 : 1 ≤ x := le_of_not_ge hx1
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hi : x⁻¹ ≤ 1 := (inv_le_one₀ hxpos).mpr hx1
    have hi3 : (x ^ 3)⁻¹ ≤ 1 := (inv_le_one₀ (pow_pos hxpos 3)).mpr (by nlinarith [sq_nonneg (x-1), mul_nonneg (by linarith : 0 ≤ x-1) (by nlinarith : 0 ≤ x^2+x+1)])
    have hu : (1 + x ^ 2) * gaussianUpperMillsRatio x - x ≤ x⁻¹ := by
      calc
        _ ≤ (1 + x ^ 2) * x⁻¹ - x :=
          sub_le_sub_right (mul_le_mul_of_nonneg_left
            (gaussianUpperMillsRatio_le_inv hxpos) (by positivity)) x
        _ = _ := by field_simp; ring
    have hl : -(x ^ 3)⁻¹ ≤ (1 + x ^ 2) * gaussianUpperMillsRatio x - x := by
      calc
        _ = (1 + x ^ 2) * (x⁻¹ - (x ^ 3)⁻¹) - x := by
          field_simp
          ring
        _ ≤ _ := sub_le_sub_right (mul_le_mul_of_nonneg_left
          (inv_sub_inv_cube_le_gaussianUpperMillsRatio hxpos) (by positivity)) x
    rw [abs_le]
    constructor <;> linarith

/-- At positive arguments, the derivative of the absolute-value Stein slope
is `2φ(0) * ((1+x²) R(x)-x)`. -/
lemma hasDerivAt_absoluteSteinSlope_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt absoluteSteinSlope
      ((2 * standardGaussianPDF 0) * ((1 + x ^ 2) * gaussianUpperMillsRatio x - x)) x := by
  have hd := (((hasDerivAt_id x).mul
    (hasDerivAt_gaussianUpperMillsRatio x)).sub_const 1).const_mul (2 * standardGaussianPDF 0)
  have he : absoluteSteinSlope =ᶠ[nhds x]
      (fun y => (2 * standardGaussianPDF 0) * (y * gaussianUpperMillsRatio y - 1)) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [absoluteSteinSlope_eq, abs_of_pos hy]
  exact (hd.congr_of_eventuallyEq he).congr_deriv (by simp only [id_eq]; ring)

/-- At negative arguments, the derivative of the even absolute-value Stein slope
is the negative of its positive-argument formula at the reflected argument. -/
lemma hasDerivAt_absoluteSteinSlope_of_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt absoluteSteinSlope
      (-(2 * standardGaussianPDF 0) *
        ((1 + (-x) ^ 2) * gaussianUpperMillsRatio (-x) - (-x))) x := by
  have h := (hasDerivAt_absoluteSteinSlope_of_pos (neg_pos.mpr hx)).comp x
    (hasDerivAt_id x).neg
  have he : absoluteSteinSlope = absoluteSteinSlope ∘ Neg.neg := by
    funext y
    change absoluteSteinSlope y = absoluteSteinSlope (-y)
    simp only [absoluteSteinSlope_eq, abs_neg]
  rw [← he] at h
  exact h.congr_deriv (by ring)

/-- An explicit nonnegative Lipschitz constant for the absolute-value Stein slope:
`2φ(0) * (4 * (2 + φ(0)⁻¹) + 1)`. -/
noncomputable def absoluteSteinSlopeConstant : ℝ≥0 :=
  ⟨(2 * standardGaussianPDF 0) * (4 * (2 + (standardGaussianPDF 0)⁻¹) + 1), by
    have := (standardGaussianPDF_pos 0).le
    positivity⟩
/-- The absolute-value Stein slope constant has its stated explicit density formula. -/
lemma absoluteSteinSlopeConstant_eq :
    (absoluteSteinSlopeConstant : ℝ) =
      (2 * standardGaussianPDF 0) * (4 * (2 + (standardGaussianPDF 0)⁻¹) + 1) := rfl

/-- Away from zero, the absolute-value Stein slope has a derivative bounded
in absolute value by its explicit slope constant. -/
lemma absoluteSteinSlope_hasDerivAt_bound {x : ℝ} (hx : x ≠ 0) :
    ∃ d : ℝ, HasDerivAt absoluteSteinSlope d x ∧ |d| ≤ absoluteSteinSlopeConstant := by
  have hm := (standardGaussianPDF_pos 0).le
  rcases lt_or_gt_of_ne hx with hx | hx
  · refine ⟨_, hasDerivAt_absoluteSteinSlope_of_neg hx, ?_⟩
    rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) hm),
      absoluteSteinSlopeConstant_eq]
    exact mul_le_mul_of_nonneg_left
      (abs_gaussianUpperMillsRatio_second_factor_le (neg_nonneg.mpr hx.le)) (by positivity)
  · refine ⟨_, hasDerivAt_absoluteSteinSlope_of_pos hx, ?_⟩
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hm),
      absoluteSteinSlopeConstant_eq]
    exact mul_le_mul_of_nonneg_left
      (abs_gaussianUpperMillsRatio_second_factor_le hx.le) (by positivity)

/-- The absolute-value Stein solution is continuous everywhere. -/
lemma continuous_absoluteStein : Continuous absoluteStein :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_absoluteStein x).continuousAt

/-- Away from zero, the derivative of the absolute-value Stein slope is
bounded by its explicit Lipschitz constant. -/
lemma abs_deriv_absoluteSteinSlope_le {x : ℝ} (hx : x ≠ 0) :
    |deriv absoluteSteinSlope x| ≤ absoluteSteinSlopeConstant := by
  obtain ⟨d, hd, hb⟩ := absoluteSteinSlope_hasDerivAt_bound hx
  rw [hd.deriv]
  exact hb

/-- On an interval contained in either closed half-line, slope increments
are bounded by the explicit constant times the interval length. -/
private lemma abs_absoluteSteinSlope_sub_le_of_interval {a b : ℝ}
    (hab : a ≤ b) (hz : 0 ≤ a ∨ b ≤ 0) :
    |absoluteSteinSlope b - absoluteSteinSlope a| ≤ absoluteSteinSlopeConstant * (b-a) := by
  obtain rfl | hab := hab.eq_or_lt
  · simp
  have hne (x : ℝ) (hx : x ∈ Set.Ioo a b) : x ≠ 0 := by
    rcases hz with hz | hz <;> linarith [hx.1, hx.2]
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope absoluteSteinSlope
    (deriv absoluteSteinSlope) hab continuous_absoluteSteinSlope.continuousOn
    (fun x hx => by
      obtain ⟨d, hd, _⟩ := absoluteSteinSlope_hasDerivAt_bound (hne x hx)
      exact hd.differentiableAt.hasDerivAt)
  have hbound := abs_deriv_absoluteSteinSlope_le (hne c hc)
  rw [he, abs_div, abs_of_pos (sub_pos.mpr hab)] at hbound
  exact (div_le_iff₀ (sub_pos.mpr hab)).mp hbound

/-- The derivative of the absolute-value Stein solution is globally Lipschitz
with the explicit constant `absoluteSteinSlopeConstant`. [CGS11, §2.1], with a coarse constant.

**Proof sketch.** The Mills estimates bound its derivative off zero.
The mean value theorem bounds increments on either half-line. Split intervals
crossing zero and add these estimates, using continuity at the split point. -/
lemma lipschitzWith_absoluteSteinSlope : LipschitzWith absoluteSteinSlopeConstant absoluteSteinSlope := by
  rw [lipschitzWith_iff_dist_le_mul]
  have hordered (a b : ℝ) (hab : a ≤ b) :
      |absoluteSteinSlope b - absoluteSteinSlope a| ≤
        absoluteSteinSlopeConstant * |b-a| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    by_cases ha : 0 ≤ a
    · exact abs_absoluteSteinSlope_sub_le_of_interval hab (Or.inl ha)
    by_cases hb : b ≤ 0
    · exact abs_absoluteSteinSlope_sub_le_of_interval hab (Or.inr hb)
    have hleft := abs_absoluteSteinSlope_sub_le_of_interval (le_of_not_ge ha) (Or.inr le_rfl)
    have hright := abs_absoluteSteinSlope_sub_le_of_interval (le_of_not_ge hb) (Or.inl le_rfl)
    calc
      _ ≤ |absoluteSteinSlope b - absoluteSteinSlope 0| +
          |absoluteSteinSlope 0 - absoluteSteinSlope a| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  intro a b
  simp only [Real.dist_eq]
  rcases le_total a b with hab | hab
  · simpa only [abs_sub_comm] using hordered a b hab
  · exact hordered b a hab
/-- The first-order defect of the absolute-value Stein solution is at most
its slope constant times the squared increment.

**Proof sketch.** The mean value theorem expresses the solution increment
using the slope at an intermediate point. Lipschitz continuity compares that
slope with the slope at the base point. The intermediate point is no farther
from the base point than the other endpoint. -/
lemma abs_absoluteStein_taylor_defect_le (x t : ℝ) :
    |absoluteStein (x+t)-absoluteStein x-t*absoluteSteinSlope x| ≤
      (absoluteSteinSlopeConstant : ℝ) * t ^ 2 := by
  let K : ℝ := absoluteSteinSlopeConstant
  have hfinish (c : ℝ) (hd : absoluteStein (x+t)-absoluteStein x =
      absoluteSteinSlope c*t) (hc : |c-x| ≤ |t|) :
      |absoluteStein (x+t)-absoluteStein x-t*absoluteSteinSlope x| ≤ K*t ^ 2 := by
    have hL : |absoluteSteinSlope c-absoluteSteinSlope x| ≤ K* |c-x| := by
      simpa only [Real.dist_eq] using lipschitzWith_absoluteSteinSlope.dist_le_mul c x
    calc
      _ = |absoluteSteinSlope c-absoluteSteinSlope x| * |t| := by rw [hd]; rw [← abs_mul]; congr 1; ring
      _ ≤ (K* |c-x|)* |t| := mul_le_mul_of_nonneg_right hL (abs_nonneg _)
      _ ≤ (K* |t|)* |t| := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (show 0 ≤ K from NNReal.coe_nonneg _)) (abs_nonneg _)
      _ = _ := by rw [mul_assoc, ← sq, sq_abs]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope absoluteStein absoluteSteinSlope
      (show x+t < x by linarith) continuous_absoluteStein.continuousOn
      (fun y _ => hasDerivAt_absoluteStein y)
    apply hfinish c
    · have h := (eq_div_iff (show x-(x+t) ≠ 0 by linarith)).mp he
      nlinarith
    · rw [abs_of_neg (show c-x < 0 by linarith [hc.2]), abs_of_neg ht]
      linarith [hc.1]
  · simp
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope absoluteStein absoluteSteinSlope
      (show x < x+t by linarith) continuous_absoluteStein.continuousOn
      (fun y _ => hasDerivAt_absoluteStein y)
    apply hfinish c
    · have h := (eq_div_iff (show x+t-x ≠ 0 by linarith)).mp he
      nlinarith
    · rw [abs_of_pos (show 0 < c-x by linarith [hc.1]), abs_of_pos ht]
      linarith [hc.2]

/-- The absolute-value Stein slope is bounded in absolute value by `2φ(0)`.
[CGS11, §2.1], specialized to the absolute-value test function. -/
lemma abs_absoluteSteinSlope_le (x : ℝ) :
    |absoluteSteinSlope x| ≤ 2 * standardGaussianPDF 0 := by
  have hm := (standardGaussianPDF_pos 0).le
  have hlo : 0 ≤ |x| * gaussianUpperMillsRatio |x| :=
    mul_nonneg (abs_nonneg _) (gaussianUpperMillsRatio_pos _).le
  have hhi : |x| * gaussianUpperMillsRatio |x| ≤ 1 := by
    rcases eq_or_lt_of_le (abs_nonneg x) with hx | hx
    · rw [← hx, zero_mul]
      norm_num
    · have h := mul_le_mul_of_nonneg_left
        (gaussianUpperMillsRatio_le_inv hx) (abs_nonneg x)
      rw [mul_inv_cancel₀ hx.ne'] at h
      exact h
  rw [absoluteSteinSlope_eq, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hm)]
  have hs : |(|x| * gaussianUpperMillsRatio |x| - 1)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * standardGaussianPDF 0 by positivity)


end BooleanAnalysis.ThresholdFunctions

