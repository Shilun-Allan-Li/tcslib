/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import Mathlib.Probability.Moments.Variance
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.Stein

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Ramps and truncated squares for concentration of independent sums

## Main definitions

* `intervalRamp`: a centered, bounded, monotone function with slope one on an interval.
* `truncatedSquare`: the square of a real number, truncated outside a prescribed radius.

## Main results

* The ramp is bounded, one-Lipschitz, and has nonnegative increment products.
* The truncation error and the square of a truncated square are controlled by
  the third absolute moment. These estimates need no fourth-moment hypothesis.

These are technical ingredients for a non-circular concentration estimate in
Stein's proof of the Berry--Esseen theorem.

## References

* [CGS11] Louis H. Y. Chen, Larry Goldstein, and Qi-Man Shao,
  *Normal Approximation by Stein's Method*, Springer, 2011, Chapter 2,
  §2.3.1 (independent sums).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace BooleanAnalysis.ThresholdFunctions

/-- The centered clamp to `[a,b]`; when `a ≤ b` it equals `x-(a+b)/2`
on that interval and is constant outside it. -/
noncomputable def intervalRamp (a b x : ℝ) : ℝ :=
  min (max x a) b - (a + b) / 2

/-- The interval ramp is the centered minimum of the upper endpoint and the
maximum of the input with the lower endpoint. -/
lemma intervalRamp_eq (a b x : ℝ) :
    intervalRamp a b x = min (max x a) b - (a + b) / 2 := rfl

/-- The ramp is affine with slope one inside its interval. -/
lemma intervalRamp_of_mem {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    intervalRamp a b x = x - (a + b) / 2 := by
  rw [intervalRamp_eq, max_eq_left hx.1, min_eq_left hx.2]

/-- The absolute value of the centered ramp is at most half the interval length. -/
lemma abs_intervalRamp_le {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    |intervalRamp a b x| ≤ (b - a) / 2 := by
  have hlo : a ≤ min (max x a) b := le_min (le_max_right _ _) hab
  have hhi : min (max x a) b ≤ b := min_le_right _ _
  rw [intervalRamp_eq, abs_le]
  constructor <;> linarith

/-- The interval ramp is nondecreasing. -/
lemma monotone_intervalRamp (a b : ℝ) : Monotone (intervalRamp a b) := by
  intro x y hxy
  rw [intervalRamp_eq, intervalRamp_eq]
  exact sub_le_sub_right (min_le_min_right b (max_le_max_right a hxy)) _

/-- Clamping and centering preserve the one-Lipschitz bound. -/
lemma lipschitzWith_intervalRamp (a b : ℝ) : LipschitzWith 1 (intervalRamp a b) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa only [intervalRamp_eq, Real.dist_eq, sub_sub_sub_cancel_right] using
    (((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).max_const a).min_const b).dist_le_mul x y

/-- The product of an input increment with the corresponding ramp increment
is nonnegative. -/
lemma intervalRamp_increment_nonneg (a b x t : ℝ) :
    0 ≤ t * (intervalRamp a b (x + t) - intervalRamp a b x) := by
  rcases le_total 0 t with ht | ht
  · exact mul_nonneg ht (sub_nonneg.mpr
      (monotone_intervalRamp a b (by linarith)))
  · exact mul_nonneg_of_nonpos_of_nonpos ht (sub_nonpos.mpr
      (monotone_intervalRamp a b (by linarith)))

/-- If both endpoints of an increment are in the ramp's affine region, its
increment product is the square of the input increment. -/
lemma intervalRamp_increment_eq_sq {a b x t : ℝ}
    (hx : x ∈ Set.Icc a b) (hxt : x + t ∈ Set.Icc a b) :
    t * (intervalRamp a b (x + t) - intervalRamp a b x) = t ^ 2 := by
  rw [intervalRamp_of_mem hxt, intervalRamp_of_mem hx]
  ring

/-- A square truncated outside the radius `δ`. -/
noncomputable def truncatedSquare (δ x : ℝ) : ℝ :=
  if |x| ≤ δ then x ^ 2 else 0

/-- The truncated square equals the square inside its truncation radius and
zero outside it. -/
lemma truncatedSquare_eq (δ x : ℝ) :
    truncatedSquare δ x = if |x| ≤ δ then x ^ 2 else 0 := rfl

/-- A truncated square is nonnegative. -/
lemma truncatedSquare_nonneg (δ x : ℝ) : 0 ≤ truncatedSquare δ x := by
  rw [truncatedSquare_eq]
  split_ifs <;> positivity

/-- Truncating a square can only decrease it. -/
lemma truncatedSquare_le_sq (δ x : ℝ) : truncatedSquare δ x ≤ x ^ 2 := by
  rw [truncatedSquare_eq]
  split_ifs <;> nlinarith [sq_nonneg x]

/-- The truncated square is bounded by the square of a nonnegative truncation
radius. -/
lemma truncatedSquare_le_radius_sq {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    truncatedSquare δ x ≤ δ ^ 2 := by
  rw [truncatedSquare_eq]
  split_ifs with hx
  · nlinarith [sq_abs x, abs_nonneg x]
  · positivity

/-- The discarded square is bounded by the third absolute power divided by
the truncation radius. -/
lemma sq_sub_truncatedSquare_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    x ^ 2 - truncatedSquare δ x ≤ |x| ^ 3 / δ := by
  rw [truncatedSquare_eq]
  split_ifs with hx
  · simp only [sub_self]
    positivity
  · rw [sub_zero, le_div_iff₀ hδ]
    calc
      _ = |x| ^ 2 * δ := by rw [sq_abs]
      _ ≤ |x| ^ 2 * |x| :=
        mul_le_mul_of_nonneg_left (le_of_not_ge hx) (sq_nonneg _)
      _ = _ := by ring

/-- The second moment of a truncated square is controlled by the third
absolute moment times its truncation radius. -/
lemma truncatedSquare_sq_le {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    truncatedSquare δ x ^ 2 ≤ δ * |x| ^ 3 := by
  rw [truncatedSquare_eq]
  split_ifs with hx
  · calc
      _ = |x| ^ 3 * |x| := by rw [← sq_abs x]; ring
      _ ≤ |x| ^ 3 * δ := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := mul_comm _ _
  · simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity

/-- The truncated square is a measurable function. -/
lemma measurable_truncatedSquare (δ : ℝ) : Measurable (truncatedSquare δ) := by
  change Measurable (fun x : ℝ ↦ if |x| ≤ δ then x ^ 2 else 0)
  exact (measurable_id.pow_const 2).ite
    (measurableSet_le measurable_id.abs measurable_const) measurable_const

/-- On a finite measure space, the truncated square of a measurable random
variable has every finite or infinite integrability exponent. -/
lemma memLp_truncatedSquare {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {δ : ℝ} (hδ : 0 ≤ δ)
    (p : ℝ≥0∞) : MemLp (fun ω ↦ truncatedSquare δ (X ω)) p μ := by
  apply MemLp.of_bound ((measurable_truncatedSquare δ).comp hX).aestronglyMeasurable
    (δ ^ 2)
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (truncatedSquare_nonneg δ (X ω))]
    exact truncatedSquare_le_radius_sq hδ (X ω)

/-- In expectation, truncating a square loses at most its third absolute
moment divided by the truncation radius. -/
lemma integral_sq_sub_truncatedSquare_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (hX2 : MemLp X 2 μ)
    (hX3 : Integrable (fun ω ↦ |X ω| ^ 3) μ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ ω, X ω ^ 2 ∂μ) - (∫ ω, truncatedSquare δ (X ω) ∂μ) ≤
      (∫ ω, |X ω| ^ 3 ∂μ) / δ := by
  have hq := (memLp_truncatedSquare μ hX hδ.le 2).integrable (by norm_num)
  calc
    _ = ∫ ω, X ω ^ 2 - truncatedSquare δ (X ω) ∂μ :=
      (integral_sub hX2.integrable_sq hq).symm
    _ ≤ ∫ ω, |X ω| ^ 3 / δ ∂μ :=
      integral_mono (hX2.integrable_sq.sub hq) (hX3.div_const δ)
        (fun ω ↦ sq_sub_truncatedSquare_le hδ (X ω))
    _ = _ := integral_div _ _

/-- The variance of a truncated square is at most its third absolute moment
times the truncation radius. -/
lemma variance_truncatedSquare_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (hX3 : Integrable (fun ω ↦ |X ω| ^ 3) μ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    variance (fun ω ↦ truncatedSquare δ (X ω)) μ ≤
      δ * ∫ ω, |X ω| ^ 3 ∂μ := by
  calc
    _ ≤ ∫ ω, truncatedSquare δ (X ω) ^ 2 ∂μ :=
      variance_le_expectation_sq ((measurable_truncatedSquare δ).comp hX).aestronglyMeasurable
    _ ≤ ∫ ω, δ * |X ω| ^ 3 ∂μ :=
      integral_mono (memLp_truncatedSquare μ hX hδ 2).integrable_sq (hX3.const_mul δ)
        (fun ω ↦ truncatedSquare_sq_le hδ (X ω))
    _ = _ := integral_const_mul _ _

/-- For independent inputs, the variance of the sum of truncated squares is
bounded by the sum of third absolute moments times the truncation radius.

**Proof sketch.** Measurable transformations preserve independence, so the
variances add. Bound each truncated-square variance by its second moment and
apply the pointwise fourth-to-third-power bound on the truncated region. -/
lemma variance_sum_truncatedSquare_le {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hI : iIndepFun X μ)
    (hX3 : ∀ i, Integrable (fun ω ↦ |X i ω| ^ 3) μ) {δ : ℝ} (hδ : 0 ≤ δ) :
    variance (fun ω ↦ ∑ i, truncatedSquare δ (X i ω)) μ ≤
      δ * ∑ i, ∫ ω, |X i ω| ^ 3 ∂μ := by
  classical
  have hqI := hI.comp (fun _ ↦ truncatedSquare δ) (fun _ ↦ measurable_truncatedSquare δ)
  have hv := IndepFun.variance_sum (s := Finset.univ)
    (fun i _ ↦ memLp_truncatedSquare μ (hX i) hδ 2)
    (fun i _ j _ hij ↦ hqI.indepFun hij)
  have he : (fun ω ↦ ∑ i, truncatedSquare δ (X i ω)) =
      ∑ i, (fun ω ↦ truncatedSquare δ (X i ω)) := by
    funext ω
    simp only [Finset.sum_apply]
  rw [he, hv, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ variance_truncatedSquare_le μ (hX i) (hX3 i) hδ

/-- The expected absolute value of a square-integrable real random variable
is at most the square root of its second moment.

**Proof sketch.** Nonnegativity of the variance of the absolute value gives
the square of its expectation at most its second moment. -/
lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (∫ ω, |X ω| ∂μ) ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂μ) := by
  have hv := variance_nonneg (fun ω ↦ ‖X ω‖) μ
  rw [variance_eq_sub hX.norm] at hv
  simp only [Pi.pow_apply, Real.norm_eq_abs, sq_abs] at hv
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- The expected absolute centered deviation is bounded by the standard
deviation.

**Proof sketch.** Apply the second-moment estimate to the centered random
variable and identify its second moment with variance. -/
lemma integral_abs_sub_le_sqrt_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (∫ ω, |X ω - ∫ t, X t ∂μ| ∂μ) ≤ Real.sqrt (variance X μ) := by
  rw [variance_eq_integral hX.aemeasurable]
  exact integral_abs_le_sqrt_integral_sq μ (hX.sub (memLp_const _))

/-- The expected sum of truncated squares loses at most the total third
absolute moment divided by the truncation radius. -/
lemma integral_sum_truncatedSquare_lower {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ)
    (hX3 : ∀ i, Integrable (fun ω ↦ |X i ω| ^ 3) μ) {δ : ℝ} (hδ : 0 < δ) :
    (∑ i, ∫ ω, X i ω ^ 2 ∂μ) - (∑ i, ∫ ω, |X i ω| ^ 3 ∂μ) / δ ≤
      ∫ ω, ∑ i, truncatedSquare δ (X i ω) ∂μ := by
  classical
  rw [integral_finset_sum _ (fun i _ ↦
    (memLp_truncatedSquare μ (hX i) hδ.le 2).integrable (by norm_num))]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    integral_sq_sub_truncatedSquare_le μ (hX i) (hX2 i) (hX3 i) hδ
  rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hs
  linarith

/-- For independent inputs of total second moment one and third-moment budget
at most `β > 0`, truncating squares at radius `2β` leaves expected energy at least
one half and expected centered energy fluctuation at most `2β`.

**Proof sketch.** The expected truncation loss is at most `β/(2β)=1/2`.
Independence bounds the variance of the truncated-square sum by `2β²`;
Cauchy--Schwarz then bounds its centered absolute deviation by `2β`. -/
lemma truncatedSquare_moments {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ)
    (hI : iIndepFun X μ) (hX3 : ∀ i, Integrable (fun ω ↦ |X i ω| ^ 3) μ)
    (hsecond : (∑ i, ∫ ω, X i ω ^ 2 ∂μ) = 1) {β : ℝ} (hβ : 0 < β)
    (hthird : (∑ i, ∫ ω, |X i ω| ^ 3 ∂μ) ≤ β) :
    let Q : Ω → ℝ := fun ω ↦ ∑ i, truncatedSquare (2 * β) (X i ω)
    1 / 2 ≤ (∫ ω, Q ω ∂μ) ∧
      (∫ ω, |Q ω - ∫ t, Q t ∂μ| ∂μ) ≤ 2 * β := by
  classical
  let Q : Ω → ℝ := fun ω ↦ ∑ i, truncatedSquare (2 * β) (X i ω)
  have hq : MemLp Q 2 μ :=
    memLp_finset_sum Finset.univ fun i _ ↦
      memLp_truncatedSquare μ (hX i) (by positivity) 2
  have hlo := integral_sum_truncatedSquare_lower μ X hX hX2 hX3
    (show 0 < 2 * β by positivity)
  rw [hsecond] at hlo
  have hdiv : (∑ i, ∫ ω, |X i ω| ^ 3 ∂μ) / (2 * β) ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity : 0 < 2 * β)).2 (by linarith)
  have hv := (variance_sum_truncatedSquare_le μ X hX hI hX3
    (show 0 ≤ 2 * β by positivity)).trans
      (mul_le_mul_of_nonneg_left hthird (show 0 ≤ 2 * β by positivity))
  refine ⟨by linarith, (integral_abs_sub_le_sqrt_variance μ hq).trans ?_⟩
  apply (Real.sqrt_le_iff).2
  exact ⟨by positivity, by dsimp [Q] at *; nlinarith⟩

/-- A second moment is bounded by a truncation radius squared plus the third
absolute moment divided by that radius.

**Proof sketch.** The retained square is bounded pointwise by the squared
radius. The expected discarded square satisfies the third-moment tail bound. -/
lemma integral_sq_le_radius_sq_add_third_div {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (hX2 : MemLp X 2 μ)
    (hX3 : Integrable (fun ω ↦ |X ω| ^ 3) μ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ ω, X ω ^ 2 ∂μ) ≤ δ ^ 2 + (∫ ω, |X ω| ^ 3 ∂μ) / δ := by
  have hq := (memLp_truncatedSquare μ hX hδ.le 2).integrable (by norm_num)
  have hlo := integral_sq_sub_truncatedSquare_le μ hX hX2 hX3 hδ
  have hhi : (∫ ω, truncatedSquare δ (X ω) ∂μ) ≤ δ ^ 2 := by
    calc
      _ ≤ ∫ _ : Ω, δ ^ 2 ∂μ :=
        integral_mono hq (integrable_const _) (fun ω ↦ truncatedSquare_le_radius_sq hδ.le (X ω))
      _ = _ := by simp only [integral_const, measureReal_univ_eq_one, one_smul]
  linarith

/-- A third absolute moment at most one eighth forces the second moment to be
at most one half.

**Proof sketch.** Use truncation radius one half in the second-moment bound. -/
lemma integral_sq_le_half_of_third_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (hX2 : MemLp X 2 μ)
    (hX3 : Integrable (fun ω ↦ |X ω| ^ 3) μ)
    (hthird : (∫ ω, |X ω| ^ 3 ∂μ) ≤ 1 / 8) :
    (∫ ω, X ω ^ 2 ∂μ) ≤ 1 / 2 := by
  have h := integral_sq_le_radius_sq_add_third_div μ hX hX2 hX3
    (show 0 < (1 / 2 : ℝ) by norm_num)
  norm_num at h
  linarith

/-- The product of the first absolute moment and the second moment is at most
the third absolute moment.

**Proof sketch.** Set `m = E|X|`. The nonnegative polynomial
`(|X|-m)²(|X|+m)` expands to `|X|³-m|X|²-m²|X|+m³`.
Integrating cancels the last two terms and gives the inequality. -/
lemma integral_abs_mul_integral_sq_le_third {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX2 : MemLp X 2 μ)
    (hX3 : Integrable (fun ω ↦ |X ω| ^ 3) μ) :
    (∫ ω, |X ω| ∂μ) * (∫ ω, X ω ^ 2 ∂μ) ≤ ∫ ω, |X ω| ^ 3 ∂μ := by
  let m : ℝ := ∫ ω, |X ω| ∂μ
  have hm : 0 ≤ m := integral_nonneg (fun ω ↦ abs_nonneg (X ω))
  have hA : Integrable (fun ω ↦ |X ω|) μ := (hX2.integrable (by norm_num)).abs
  have hp (ω : Ω) : m * X ω ^ 2 + m ^ 2 * |X ω| ≤ |X ω| ^ 3 + m ^ 3 := by
    have h := mul_nonneg (sq_nonneg (|X ω| - m)) (add_nonneg (abs_nonneg (X ω)) hm)
    nlinarith [sq_abs (X ω)]
  have h := integral_mono
    ((hX2.integrable_sq.const_mul m).add (hA.const_mul (m ^ 2)))
    (hX3.add (integrable_const (m ^ 3))) hp
  simp only [Pi.add_apply] at h
  rw [integral_add (hX2.integrable_sq.const_mul m) (hA.const_mul (m ^ 2)),
    integral_const_mul, integral_const_mul,
    integral_add hX3 (integrable_const (m ^ 3)), integral_const,
    measureReal_univ_eq_one, one_smul] at h
  change m * (∫ ω, X ω ^ 2 ∂μ) ≤ ∫ ω, |X ω| ^ 3 ∂μ
  change m * (∫ ω, X ω ^ 2 ∂μ) + m ^ 2 * m ≤ (∫ ω, |X ω| ^ 3 ∂μ) + m ^ 3 at h
  nlinarith

/-- A measurable random variable with finite third absolute moment belongs to
`L²` on a finite measure space. [CGS11, §2.3.1]

**Proof sketch.** Its square is bounded by one plus its third absolute power. -/
lemma memLp_two_of_integrable_abs_cube {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hX3 : Integrable (fun ω ↦ |X ω| ^ 3) μ) : MemLp X 2 μ := by
  apply (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr
  apply ((integrable_const (1 : ℝ)).add hX3).mono'
    (hX.pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    simp only [Pi.add_apply]
    by_cases h : |X ω| ≤ 1
    · nlinarith [abs_nonneg (X ω), pow_nonneg (abs_nonneg (X ω)) 3]
    · nlinarith [abs_nonneg (X ω), sq_nonneg (|X ω| - 1)]

/-- A family whose second moments sum to one has a positive sum of third
absolute moments. Independence and centering are not needed. [CGS11, §2.3.1]

**Proof sketch.** If every nonnegative third moment were zero, every variable
would vanish almost everywhere, and all its second moments would vanish. -/
lemma sum_abs_cube_integral_pos {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) {X : ι → Ω → ℝ}
    (hX3 : ∀ i, Integrable (fun ω ↦ |X i ω| ^ 3) μ)
    (hvar : ∑ i, ∫ ω, X i ω ^ 2 ∂μ = 1) :
    0 < ∑ i, ∫ ω, |X i ω| ^ 3 ∂μ := by
  classical
  by_contra h
  have hthird (i : ι) : (∫ ω, |X i ω| ^ 3 ∂μ) = 0 := by
    apply le_antisymm
    · exact (Finset.single_le_sum (fun j _ ↦ integral_nonneg (fun ω ↦
        pow_nonneg (abs_nonneg _) _)) (Finset.mem_univ i)).trans (le_of_not_gt h)
    · exact integral_nonneg (fun ω ↦ pow_nonneg (abs_nonneg _) _)
  have hsecond (i : ι) : (∫ ω, X i ω ^ 2 ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [(integral_eq_zero_iff_of_nonneg
      (fun ω ↦ pow_nonneg (abs_nonneg (X i ω)) 3) (hX3 i)).mp (hthird i)] with ω hω
    have hz : X i ω = 0 := by
      apply abs_eq_zero.mp
      exact eq_zero_of_pow_eq_zero (show |X i ω| ^ 3 = 0 from hω)
    change X i ω ^ 2 = 0
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  simp only [hsecond, Finset.sum_const_zero] at hvar
  norm_num at hvar

/-- The mean square root of an absolute value is at most the square root of
its first absolute moment. [CGS11, §2.3.1, moment inequalities]

**Proof sketch.** Apply the second-moment bound to `sqrt |X|`, whose square is
`|X|`. Its second moment is finite by the supplied integrability hypothesis. -/
lemma integral_sqrt_abs_le_sqrt_integral_abs {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (hXi : Integrable X μ) :
    (∫ ω, Real.sqrt |X ω| ∂μ) ≤ Real.sqrt (∫ ω, |X ω| ∂μ) := by
  have hS : AEStronglyMeasurable (fun ω ↦ Real.sqrt |X ω|) μ :=
    (Real.continuous_sqrt.measurable.comp (continuous_abs.measurable.comp hX)).aestronglyMeasurable
  have hS2 : MemLp (fun ω ↦ Real.sqrt |X ω|) 2 μ := by
    apply (memLp_two_iff_integrable_sq hS).mpr
    simpa only [Real.sq_sqrt (abs_nonneg _)] using hXi.abs
  have h := integral_abs_le_sqrt_integral_sq μ hS2
  simpa only [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (abs_nonneg _)] using h

/-- A finite nonnegative weighted tail is bounded by its second moment divided
by the squared threshold. [CGS11, §2.3.1, Chebyshev's inequality]

**Proof sketch.** On the tail, the squared deviation is at least the squared
threshold. Multiply by the nonnegative weights, sum, and divide. -/
lemma sum_weight_abs_ge_le {ι : Type*} [Fintype ι] (w X : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    (∑ i, if t ≤ |X i - r| then w i else 0) ≤
      (∑ i, w i * (X i - r) ^ 2) / t ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h
  · have hs := pow_le_pow_left₀ ht.le h 2
    rw [sq_abs] at hs
    exact mul_le_mul_of_nonneg_left hs (hw i)
  · simpa only [zero_mul] using mul_nonneg (hw i) (sq_nonneg (X i - r))

end BooleanAnalysis.ThresholdFunctions
