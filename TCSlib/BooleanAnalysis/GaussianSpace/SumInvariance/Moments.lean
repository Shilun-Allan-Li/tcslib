/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.GaussianSpace.Invariance.Taylor
import TCSlib.BooleanAnalysis.GaussianSpace.Borell.Integration
import TCSlib.BooleanAnalysis.GaussianSpace.Halfspace
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.Rademacher
import Mathlib.Analysis.Calculus.Deriv.Abs

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Third absolute moments for sum comparison

## Main definitions

The existing standard Gaussian law and absolute moments are reused.

## Main results

* `Invariance.sqrt_second_moment_cubed_le_third`: comparison of second and third moments.
* `integral_abs_cube_standardGaussian`: the exact third absolute Gaussian moment.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.5, Variant Berry–Esseen Theorem.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators ENNReal

namespace BooleanAnalysis.GaussianSpace

open ThresholdFunctions

/-- The function `x |x|` has derivative `2 |x|`, including at zero. -/
private lemma hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun t : ℝ => t * |t|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · convert (hasDerivAt_id x).mul (hasDerivAt_abs_neg hx) using 1
    rw [abs_of_neg hx]
    simp only [id_eq]
    ring
  · apply hasDerivAt_iff_tendsto_slope_zero.mpr
    have h : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero] using
        (continuous_abs.continuousAt : ContinuousAt abs (0 : ℝ)).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
    simp only [abs_zero, mul_zero]
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add, sub_zero, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  · convert (hasDerivAt_id x).mul (hasDerivAt_abs_pos hx) using 1
    rw [abs_of_pos hx]
    simp only [id_eq]
    ring
/-- The cube of the second-moment norm is at most the third absolute moment.
[OD14, §11.5, proof of Variant Berry–Esseen]

**Proof sketch.** At the square root of the second moment, integrate the cubic
supporting-polynomial inequality `3 s x² ≤ 2 |x|³ + s³`. Rearrange using the
defining identity for the square root. -/
theorem Invariance.sqrt_second_moment_cubed_le_third
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 3 μ) :
    (Real.sqrt (∫ ω, X ω ^ 2 ∂μ)) ^ 3 ≤ ∫ ω, |X ω| ^ 3 ∂μ := by
  let s := Real.sqrt (∫ ω, X ω ^ 2 ∂μ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = ∫ ω, X ω ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg (fun ω => sq_nonneg _))
  have h2 : Integrable (fun ω => X ω ^ 2) μ := by
    simpa using Hypercontractivity.integrable_mul_pow_of_memLp
      (p := 3) (a := 2) (b := 0) hX hX (by omega)
  have h3 : Integrable (fun ω => |X ω| ^ 3) μ := by
    simpa only [Real.norm_eq_abs] using hX.integrable_norm_pow'
  have hp (ω : Ω) : 3 * s * X ω ^ 2 ≤ 2 * |X ω| ^ 3 + s ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (|X ω| - s))
      (show 0 ≤ 2 * |X ω| + s by positivity), sq_abs (X ω)]
  have hi := integral_mono (h2.const_mul (3 * s))
    ((h3.const_mul 2).add (integrable_const (s ^ 3))) hp
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add (h3.const_mul 2) (integrable_const (s ^ 3)),
    integral_const_mul] at hi
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at hi
  change s ^ 3 ≤ _
  nlinarith [hs2]

/-- The third absolute moment of a standard Gaussian is `2 sqrt(2/π)`.
[OD14, §11.5, Variant Berry–Esseen Theorem]

**Proof sketch.** Gaussian integration by parts with `x |x|` gives twice the
first absolute moment. Substitute the existing first-moment and density formulas. -/
lemma integral_abs_cube_standardGaussian :
    (∫ x : ℝ, |x| ^ 3 ∂standardGaussianMeasure) =
      2 * Real.sqrt (2 / Real.pi) :=
  (by
  letI : IsProbabilityMeasure standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    infer_instance
  have h2 : MemLp (fun x : ℝ => x) 2 standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    exact memLp_id_gaussianReal' 2 (by norm_num)
  have h3 : MemLp (fun x : ℝ => x) 3 standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    exact memLp_id_gaussianReal' 3 (by norm_num)
  have hu : Integrable (fun x : ℝ => x * |x|) standardGaussianMeasure :=
    h2.integrable_mul h2.abs
  have heq (x : ℝ) : x * (x * |x|) = |x| ^ 3 := by
    calc
      _ = x ^ 2 * |x| := by ring
      _ = _ := by rw [← sq_abs]; ring
  have hxu : Integrable (fun x : ℝ => x * (x * |x|)) standardGaussianMeasure := by
    simpa only [heq, Real.norm_eq_abs] using h3.integrable_norm_pow'
  have h := integral_derivative_standardGaussian (fun x => x * |x|) (fun x => 2 * |x|)
    hasDerivAt_mul_abs hu ((h2.integrable (by norm_num)).abs.const_mul 2) hxu
  simp only [heq, integral_const_mul, integral_abs_standardGaussian,
    two_mul_standardGaussianPDF_zero] at h
  exact h.symm
)

end BooleanAnalysis.GaussianSpace
