/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.AbsoluteStein
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.SteinPairing

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Normal approximation of first absolute moments

## Main definitions

This file introduces no definitions.

## Main results

* `independent_sum_abs_expectation_le`: the first absolute moment of a
  normalized sum of independent centered variables differs from the Gaussian
  value by at most an explicit constant times the third-moment budget.

The proof uses the absolute-value Stein equation directly and requires no
nonuniform distribution-function estimate.

## References

* [CGS11] Louis H. Y. Chen, Larry Goldstein, and Qi-Man Shao,
  *Normal Approximation by Stein's Method*, Springer, 2011, Chapter 2, §2.3.1.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace BooleanAnalysis.ThresholdFunctions

/-- For a normalized sum of independent centered real variables, the error
in its first absolute moment relative to `2φ(0)` is at most twice the
absolute-value Stein slope constant times the sum of third absolute moments.
[CGS11, §2.3.1], with a coarse explicit universal constant.

**Proof sketch.** Use the bounded absolute-value Stein solution in the
generic leave-one-out pairing identity. Lipschitz continuity of the slope
bounds each slope increment by the coordinate's first absolute moment. The
first-order defect is bounded by the squared increment, so weighting it by
the coordinate gives its third absolute moment. The product of a coordinate's
first and second absolute moments is at most its third moment. Sum these
bounds and use the pointwise absolute-value Stein equation. -/
lemma independent_sum_abs_expectation_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hX2 : ∀ i, MemLp (X i) 2 μ) (hInd : iIndepFun X μ)
    (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX3 : ∀ i, Integrable (fun ω => |X i ω| ^ 3) μ)
    (hsecond : (∑ i, ∫ ω, X i ω ^ 2 ∂μ) = 1) :
    |(∫ ω, |∑ i, X i ω| ∂μ) - 2 * standardGaussianPDF 0| ≤
      (2 * (absoluteSteinSlopeConstant : ℝ)) * (∑ i, ∫ ω, |X i ω| ^ 3 ∂μ) := by
  classical
  let W : Ω → ℝ := fun ω => ∑ i, X i ω
  let Y : ι → Ω → ℝ := fun i ω => W ω - X i ω
  let v : ι → ℝ := fun i => ∫ ω, X i ω ^ 2 ∂μ
  let m : ι → ℝ := fun i => ∫ ω, |X i ω| ∂μ
  let t : ι → ℝ := fun i => ∫ ω, |X i ω| ^ 3 ∂μ
  let K : ℝ := absoluteSteinSlopeConstant
  let A : ι → ℝ := fun i => ∫ ω, absoluteSteinSlope (W ω) - absoluteSteinSlope (Y i ω) ∂μ
  let R : ι → ℝ := fun i => ∫ ω, X i ω *
    (absoluteStein (W ω) - absoluteStein (Y i ω) - X i ω * absoluteSteinSlope (Y i ω)) ∂μ
  have hAe (i : ι) : |A i| ≤ K * m i := by
    apply abs_integral_le_integral_abs.trans
    calc
      _ ≤ ∫ ω, K * |X i ω| ∂μ := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun ω => abs_nonneg _
        · exact ((hX2 i).integrable (by norm_num)).abs.const_mul K
        · exact Filter.Eventually.of_forall fun ω => by
            have h := lipschitzWith_absoluteSteinSlope.dist_le_mul (W ω) (Y i ω)
            simpa only [Real.dist_eq, Y, sub_sub_cancel] using h
      _ = _ := integral_const_mul _ _
  have hRe (i : ι) : |R i| ≤ K * t i := by
    apply abs_integral_le_integral_abs.trans
    calc
      _ ≤ ∫ ω, K * |X i ω| ^ 3 ∂μ := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun ω => abs_nonneg _
        · exact (hX3 i).const_mul K
        · exact Filter.Eventually.of_forall fun ω => by
            change |X i ω * (absoluteStein (W ω) - absoluteStein (Y i ω) -
              X i ω * absoluteSteinSlope (Y i ω))| ≤ K * |X i ω| ^ 3
            rw [abs_mul]
            have h := abs_absoluteStein_taylor_defect_le (Y i ω) (X i ω)
            have he : Y i ω + X i ω = W ω := sub_add_cancel _ _
            rw [he] at h
            calc
              _ ≤ |X i ω| * (K * (X i ω) ^ 2) :=
                mul_le_mul_of_nonneg_left h (abs_nonneg _)
              _ = _ := by rw [← sq_abs (X i ω), pow_succ]; ring
      _ = _ := integral_const_mul _ _
  have hv (i : ι) : 0 ≤ v i := integral_nonneg fun ω => sq_nonneg _
  have hvm (i : ι) : v i * m i ≤ t i := by
    simpa only [mul_comm] using integral_abs_mul_integral_sq_le_third μ (hX2 i) (hX3 i)
  have hterm (i : ι) : |v i * A i - R i| ≤ (2*K) * t i := by
    calc
      _ ≤ |v i * A i| + |R i| := abs_sub _ _
      _ = v i * |A i| + |R i| := by rw [abs_mul, abs_of_nonneg (hv i)]
      _ ≤ v i * (K * m i) + K * t i :=
        add_le_add (mul_le_mul_of_nonneg_left (hAe i) (hv i)) (hRe i)
      _ ≤ (2*K) * t i := by
        have h := mul_le_mul_of_nonneg_left (hvm i) (show 0 ≤ K from NNReal.coe_nonneg _)
        nlinarith
  have hid := integral_stein_residual_eq_sum μ X hX hX2 hInd hMean hsecond
    absoluteStein absoluteSteinSlope continuous_absoluteStein.measurable
    continuous_absoluteSteinSlope.measurable
    (1 + 4 * standardGaussianPDF 0 * (2 + (standardGaussianPDF 0)⁻¹))
    (2 * standardGaussianPDF 0) abs_absoluteStein_le abs_absoluteSteinSlope_le
  change (∫ ω, absoluteSteinSlope (W ω) - W ω * absoluteStein (W ω) ∂μ) =
    ∑ i, (v i * A i - R i) at hid
  simp_rw [absoluteStein_equation] at hid
  have hWi : Integrable W μ :=
    (memLp_finset_sum Finset.univ (fun i _ => hX2 i)).integrable (by norm_num)
  rw [integral_sub hWi.abs (integrable_const _), integral_const,
    measureReal_univ_eq_one, one_smul] at hid
  change |(∫ ω, |W ω| ∂μ) - 2 * standardGaussianPDF 0| ≤ _
  rw [hid]
  calc
    _ ≤ ∑ i, |v i * A i - R i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (2*K)*t i := Finset.sum_le_sum fun i _ => hterm i
    _ = _ := (Finset.mul_sum _ _ _).symm
end BooleanAnalysis.ThresholdFunctions

