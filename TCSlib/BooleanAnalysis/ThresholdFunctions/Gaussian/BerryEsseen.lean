/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.IndependentSums
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.SteinRemainder
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.RandomWindows
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.SteinPairing
import TCSlib.BooleanAnalysis.ThresholdFunctions.GaussianBasics

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Leave-one-out estimates for the Berry--Esseen bound

## Main definitions

The explicit Stein solution from `Gaussian.Stein` is reused.

## Main results

Coordinate independence and first absolute moment estimates for the remaining
sum provide the probabilistic ingredients for the Stein residual bound.

## References

* [CGS11] Louis H. Y. Chen, Larry Goldstein, and Qi-Man Shao,
  *Normal Approximation by Stein's Method*, Springer, 2011, Chapter 2, §2.3.1.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace BooleanAnalysis.ThresholdFunctions
/-- Removing one coordinate from an independent centered sum with total second
moment one leaves first absolute moment at most one. [CGS11, §2.3.1]

**Proof sketch.** The remaining independent centered coordinates have total
second moment at most one. Cauchy--Schwarz bounds their first absolute moment
by the square root of that second moment. -/
lemma integral_abs_sum_sub_le_one {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ)
    (hInd : iIndepFun X μ) (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hsecond : (∑ i, ∫ ω, X i ω ^ 2 ∂μ) = 1) (i : ι) :
    (∫ ω, |(∑ j, X j ω) - X i ω| ∂μ) ≤ 1 := by
  classical
  let I := Finset.univ.erase i
  let Y : I → Ω → ℝ := fun j ↦ X j
  have hYInd : iIndepFun Y μ := iIndepFun.precomp
    (g := fun j : I ↦ (j : ι)) Subtype.val_injective hInd
  have he (ω : Ω) : (∑ j : I, Y j ω) = (∑ j, X j ω) - X i ω := by
    change (∑ j : I, X j ω) = _
    rw [Finset.sum_coe_sort I (fun j ↦ X j ω)]
    have h := Finset.sum_erase_add (s := Finset.univ) (a := i)
      (f := fun j ↦ X j ω) (Finset.mem_univ i)
    change (∑ j ∈ Finset.univ.erase i, X j ω) = _
    linarith
  have hs : (∫ ω, (∑ j : I, Y j ω) ^ 2 ∂μ) ≤ 1 := by
    rw [integral_sq_sum_of_independent_centered μ Y (fun j ↦ hX j)
      (fun j ↦ hX2 j) hYInd (fun j ↦ hMean j)]
    change (∑ j : I, ∫ ω, X j ω ^ 2 ∂μ) ≤ 1
    rw [Finset.sum_coe_sort I (fun j ↦ ∫ ω, X j ω ^ 2 ∂μ), ← hsecond]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun j _ _ ↦ integral_nonneg (fun ω ↦ sq_nonneg (X j ω)))
  have h := integral_abs_le_sqrt_integral_sq μ
    (memLp_finset_sum Finset.univ (fun (j : I) _ ↦ hX2 j))
  change (∫ ω, |∑ j : I, Y j ω| ∂μ) ≤ _ at h
  have hu : Real.sqrt (∫ ω, (∑ j : I, Y j ω) ^ 2 ∂μ) ≤ 1 := by
    exact (Real.sqrt_le_iff).2 ⟨by norm_num, by simpa using hs⟩
  simpa only [he] using h.trans hu

/-- An independent increment changes the Stein slope in expectation by at most
its first absolute moment times a fixed constant, plus the concentration error.
[CGS11, §2.3.1]

**Proof sketch.** Integrate the deterministic slope estimate. Independence
factors its product term, and concentration bounds the random crossing window. -/
lemma integral_abs_steinIndicatorSlope_increment_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ)
    (hXi : Integrable X μ) (hYi : Integrable Y μ)
    (hYabs : (∫ ω, |Y ω| ∂μ) ≤ 1) {d : ℝ}
    (hBound : ∀ a b : ℝ, a ≤ b →
      (μ {ω | Y ω ∈ Set.Icc a b}).toReal ≤ 2 * (b - a) + d)
    (z : ℝ) :
    (∫ ω, |steinIndicatorSlope z (Y ω + X ω) - steinIndicatorSlope z (Y ω)| ∂μ) ≤
      (6 + (2 + (standardGaussianPDF 0)⁻¹)) * (∫ ω, |X ω| ∂μ) + d := by
  let K : ℝ := 2 + (standardGaussianPDF 0)⁻¹
  let A : Set Ω := {ω | |Y ω - z| ≤ |X ω|}
  have hA : MeasurableSet A := measurableSet_le
    ((hY.sub_const z).abs) hX.abs
  have hprod := (hInd.symm.comp measurable_abs measurable_abs).integrable_mul hYi.abs hXi.abs
  have hprod' : Integrable (fun ω ↦ |Y ω| * |X ω|) μ := hprod
  have hup : Integrable (fun ω ↦ (2 * |Y ω| + K) * |X ω| +
      A.indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
    have he (ω : Ω) : (2 * |Y ω| + K) * |X ω| =
        2 * (|Y ω| * |X ω|) + K * |X ω| := by ring
    simp_rw [he]
    exact ((hprod'.const_mul 2).add (hXi.abs.const_mul K)).add
      ((integrable_const (1 : ℝ)).indicator hA)
  have hp (ω : Ω) :
      |steinIndicatorSlope z (Y ω + X ω) - steinIndicatorSlope z (Y ω)| ≤
      (2 * |Y ω| + K) * |X ω| + A.indicator (fun _ ↦ (1 : ℝ)) ω := by
    simpa only [Set.indicator_apply, Set.mem_setOf_eq] using
      abs_steinIndicatorSlope_sub_le z (Y ω) (X ω)
  have he (ω : Ω) : (2 * |Y ω| + K) * |X ω| =
      2 * (|Y ω| * |X ω|) + K * |X ω| := by ring
  have hle := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun ω ↦ abs_nonneg
      (steinIndicatorSlope z (Y ω + X ω) - steinIndicatorSlope z (Y ω))))
    hup (Filter.Eventually.of_forall hp)
  simp_rw [he] at hle
  have hsi : Integrable (fun ω ↦ 2 * (|Y ω| * |X ω|) + K * |X ω|) μ :=
    (hprod'.const_mul 2).add (hXi.abs.const_mul K)
  rw [integral_add hsi
      ((integrable_const (1 : ℝ)).indicator hA),
    integral_add (hprod'.const_mul 2) (hXi.abs.const_mul K),
    integral_const_mul, integral_const_mul,
    integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one] at hle
  have hfactor := (hInd.symm.comp measurable_abs measurable_abs).integral_fun_mul_eq_mul_integral
    hY.abs.aestronglyMeasurable hX.abs.aestronglyMeasurable
  change (∫ ω, |Y ω| * |X ω| ∂μ) =
    (∫ ω, |Y ω| ∂μ) * (∫ ω, |X ω| ∂μ) at hfactor
  rw [hfactor] at hle
  have hw := independent_random_window_probability_le μ hX hY hInd hXi hBound z
  have hm := mul_le_mul_of_nonneg_right hYabs (integral_nonneg (μ := μ) (fun ω ↦ abs_nonneg (X ω)))
  change _ ≤ (6 + K) * _ + d
  change _ ≤ 2 * ((∫ ω, |Y ω| ∂μ) * (∫ ω, |X ω| ∂μ)) +
    K * (∫ ω, |X ω| ∂μ) + (μ A).toReal at hle
  change (μ A).toReal ≤ _ at hw
  nlinarith

/-- The increment-weighted Stein Taylor defect is controlled by the third
absolute moment and the square-weighted concentration error. [CGS11, §2.3.1]

**Proof sketch.** Integrate the deterministic Taylor bound. Independence
factors the smooth term; the square-weighted random-window estimate bounds the
threshold crossing term without requiring a fourth moment. -/
lemma integral_abs_mul_steinIndicator_taylor_defect_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ)
    (hX2 : Integrable (fun ω ↦ X ω ^ 2) μ)
    (hX3 : Integrable (fun ω ↦ |X ω| ^ 3) μ) (hYi : Integrable Y μ)
    (hYabs : (∫ ω, |Y ω| ∂μ) ≤ 1) {d : ℝ}
    (hBound : ∀ a b : ℝ, a ≤ b →
      (μ {ω | Y ω ∈ Set.Icc a b}).toReal ≤ 2 * (b - a) + d)
    (z : ℝ) :
    (∫ ω, |X ω| * |steinIndicator z (Y ω + X ω) - steinIndicator z (Y ω) -
      X ω * steinIndicatorSlope z (Y ω)| ∂μ) ≤
      (6 + (2 + (standardGaussianPDF 0)⁻¹)) * (∫ ω, |X ω| ^ 3 ∂μ) +
        d * (∫ ω, X ω ^ 2 ∂μ) := by
  let K : ℝ := 2 + (standardGaussianPDF 0)⁻¹
  let A : Set Ω := {ω | |Y ω - z| ≤ |X ω|}
  have hA : MeasurableSet A := measurableSet_le ((hY.sub_const z).abs) hX.abs
  have hprod := (hInd.symm.comp measurable_abs (measurable_abs.pow_const 3)).integrable_mul
    hYi.abs hX3
  have hprod' : Integrable (fun ω ↦ |Y ω| * |X ω| ^ 3) μ := hprod
  have he (ω : Ω) : (2 * |Y ω| + K) * |X ω| ^ 3 =
      2 * (|Y ω| * |X ω| ^ 3) + K * |X ω| ^ 3 := by ring
  have hup : Integrable (fun ω ↦ (2 * |Y ω| + K) * |X ω| ^ 3 +
      A.indicator (fun ω ↦ X ω ^ 2) ω) μ := by
    simp_rw [he]
    exact ((hprod'.const_mul 2).add (hX3.const_mul K)).add (hX2.indicator hA)
  have hp (ω : Ω) :
      |X ω| * |steinIndicator z (Y ω + X ω) - steinIndicator z (Y ω) -
        X ω * steinIndicatorSlope z (Y ω)| ≤
      (2 * |Y ω| + K) * |X ω| ^ 3 + A.indicator (fun ω ↦ X ω ^ 2) ω := by
    have h := mul_le_mul_of_nonneg_left
      (abs_steinIndicator_taylor_defect_le z (Y ω) (X ω)) (abs_nonneg (X ω))
    have hs : |X ω| * ((2 * |Y ω| + K) * |X ω| ^ 2 +
        |X ω| * (if |Y ω - z| ≤ |X ω| then 1 else 0)) =
        (2 * |Y ω| + K) * |X ω| ^ 3 +
          A.indicator (fun ω ↦ X ω ^ 2) ω := by
      change _ = (2 * |Y ω| + K) * |X ω| ^ 3 +
        (if |Y ω - z| ≤ |X ω| then X ω ^ 2 else 0)
      split_ifs <;> nlinarith [sq_abs (X ω)]
    exact h.trans_eq hs
  have hle := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun ω ↦ mul_nonneg (abs_nonneg (X ω)) (abs_nonneg _)))
    hup (Filter.Eventually.of_forall hp)
  simp_rw [he] at hle
  have hsi : Integrable (fun ω ↦ 2 * (|Y ω| * |X ω| ^ 3) + K * |X ω| ^ 3) μ :=
    (hprod'.const_mul 2).add (hX3.const_mul K)
  rw [integral_add hsi (hX2.indicator hA),
    integral_add (hprod'.const_mul 2) (hX3.const_mul K),
    integral_const_mul, integral_const_mul] at hle
  have hfactor := (hInd.symm.comp measurable_abs (measurable_abs.pow_const 3)).integral_fun_mul_eq_mul_integral
    hY.abs.aestronglyMeasurable (hX.abs.pow_const 3).aestronglyMeasurable
  change (∫ ω, |Y ω| * |X ω| ^ 3 ∂μ) =
    (∫ ω, |Y ω| ∂μ) * (∫ ω, |X ω| ^ 3 ∂μ) at hfactor
  rw [hfactor] at hle
  have hw := independent_random_window_sq_integral_le μ hX hY hInd hX2 hX3 hBound z
  have hm := mul_le_mul_of_nonneg_right hYabs
    (integral_nonneg (μ := μ) (fun ω ↦ by positivity : ∀ ω, 0 ≤ |X ω| ^ 3))
  change _ ≤ (6 + K) * _ + d * _
  change (∫ ω, A.indicator (fun ω ↦ X ω ^ 2) ω ∂μ) ≤ _ at hw
  nlinarith

/-- The Stein residual of a centered independent sum separates into slope
increments and coordinate-weighted Taylor defects. [CGS11, §2.3.1]

**Proof sketch.** Expand the leave-one-out pairing identity. Independence
factors each removed coordinate's square against the remaining Stein slope,
and the total second moment one supplies the coefficient of the full slope. -/
lemma integral_steinIndicator_residual_eq_sum {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hX2 : ∀ i, MemLp (X i) 2 μ) (hInd : iIndepFun X μ)
    (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hsecond : (∑ i, ∫ ω, X i ω ^ 2 ∂μ) = 1) (z : ℝ) :
    let W : Ω → ℝ := fun ω ↦ ∑ i, X i ω
    let Y : ι → Ω → ℝ := fun i ω ↦ W ω - X i ω
    (∫ ω, steinIndicatorSlope z (W ω) - W ω * steinIndicator z (W ω) ∂μ) =
      ∑ i, ((∫ ω, X i ω ^ 2 ∂μ) *
        (∫ ω, steinIndicatorSlope z (W ω) - steinIndicatorSlope z (Y i ω) ∂μ) -
        ∫ ω, X i ω * (steinIndicator z (W ω) - steinIndicator z (Y i ω) -
          X i ω * steinIndicatorSlope z (Y i ω)) ∂μ) := by
  exact integral_stein_residual_eq_sum μ X hX hX2 hInd hMean hsecond
    (steinIndicator z) (steinIndicatorSlope z) (continuous_steinIndicator z).measurable
    (measurable_steinIndicatorSlope z) (2 + (standardGaussianPDF 0)⁻¹) 2
    (fun x ↦ by rw [abs_of_pos (steinIndicator_pos z x)]; exact steinIndicator_le_uniform z x)
    (abs_steinIndicatorSlope_le_two z)

/-- For a normalized independent centered sum with third-moment budget at
most one eighth, the half-line Stein residual is bounded linearly in that
budget, uniformly in the half-line threshold. [CGS11, §2.3.1]

**Proof sketch.** Use the leave-one-out decomposition. Concentration controls
each slope increment and Taylor defect; independence bounds the remaining
first absolute moments by one. The product of each coordinate's first and
second moments is bounded by its third absolute moment. Sum these estimates. -/
lemma abs_integral_steinIndicator_residual_le {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hX2 : ∀ i, MemLp (X i) 2 μ) (hInd : iIndepFun X μ)
    (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hX3 : ∀ i, Integrable (fun ω ↦ |X i ω| ^ 3) μ)
    (hsecond : (∑ i, ∫ ω, X i ω ^ 2 ∂μ) = 1)
    {β : ℝ} (hβ : 0 < β) (hsmall : β ≤ 1 / 8)
    (hthird : (∑ i, ∫ ω, |X i ω| ^ 3 ∂μ) ≤ β) (z : ℝ) :
    |∫ ω, steinIndicatorSlope z (∑ i, X i ω) -
      (∑ i, X i ω) * steinIndicator z (∑ i, X i ω) ∂μ| ≤
      (140 + 2 * (2 + (standardGaussianPDF 0)⁻¹)) * β := by
  classical
  let W : Ω → ℝ := fun ω ↦ ∑ i, X i ω
  let Y : ι → Ω → ℝ := fun i ω ↦ W ω - X i ω
  let v : ι → ℝ := fun i ↦ ∫ ω, X i ω ^ 2 ∂μ
  let m : ι → ℝ := fun i ↦ ∫ ω, |X i ω| ∂μ
  let t : ι → ℝ := fun i ↦ ∫ ω, |X i ω| ^ 3 ∂μ
  let K : ℝ := 2 + (standardGaussianPDF 0)⁻¹
  let A : ι → ℝ := fun i ↦ ∫ ω, steinIndicatorSlope z (W ω) -
    steinIndicatorSlope z (Y i ω) ∂μ
  let R : ι → ℝ := fun i ↦ ∫ ω, X i ω *
    (steinIndicator z (W ω) - steinIndicator z (Y i ω) -
      X i ω * steinIndicatorSlope z (Y i ω)) ∂μ
  have hW : Measurable W := Finset.measurable_sum _ (fun i _ ↦ hX i)
  have hW2 : MemLp W 2 μ := memLp_finset_sum _ (fun i _ ↦ hX2 i)
  have hY (i : ι) : Measurable (Y i) := hW.sub (hX i)
  have hYi (i : ι) : Integrable (Y i) μ :=
    (hW2.sub (hX2 i)).integrable (by norm_num)
  have hYiabs (i : ι) : (∫ ω, |Y i ω| ∂μ) ≤ 1 :=
    integral_abs_sum_sub_le_one μ X hX hX2 hInd hMean hsecond i
  have hbound (i : ι) (a b : ℝ) (hab : a ≤ b) :
      (μ {ω | Y i ω ∈ Set.Icc a b}).toReal ≤ 2 * (b - a) + 64 * β :=
    leave_one_out_interval_probability_le μ X hX hX2 hInd hMean hX3
      hsecond hβ hsmall hthird i hab
  have hind (i : ι) : IndepFun (X i) (Y i) μ := indepFun_sum_sub μ X hX hInd i
  have hAe (i : ι) : |A i| ≤ (6 + K) * m i + 64 * β := by
    have h := integral_abs_steinIndicatorSlope_increment_le μ (hX i) (hY i) (hind i)
      ((hX2 i).integrable (by norm_num)) (hYi i) (hYiabs i) (hbound i) z
    have he (ω : Ω) : Y i ω + X i ω = W ω := sub_add_cancel _ _
    simp_rw [he] at h
    exact abs_integral_le_integral_abs.trans h
  have hRe (i : ι) : |R i| ≤ (6 + K) * t i + 64 * β * v i := by
    have h := integral_abs_mul_steinIndicator_taylor_defect_le μ (hX i) (hY i) (hind i)
      (hX2 i).integrable_sq (hX3 i) (hYi i) (hYiabs i) (hbound i) z
    have he (ω : Ω) : Y i ω + X i ω = W ω := sub_add_cancel _ _
    simp_rw [he] at h
    have hl : |R i| ≤ ∫ ω, |X i ω| *
        |steinIndicator z (W ω) - steinIndicator z (Y i ω) -
          X i ω * steinIndicatorSlope z (Y i ω)| ∂μ := by
      simpa only [abs_mul] using
        (abs_integral_le_integral_abs (f := fun ω ↦ X i ω *
          (steinIndicator z (W ω) - steinIndicator z (Y i ω) -
            X i ω * steinIndicatorSlope z (Y i ω))) (μ := μ))
    exact hl.trans h
  have hv (i : ι) : 0 ≤ v i := integral_nonneg (fun ω ↦ sq_nonneg (X i ω))
  have hK : 0 ≤ K := by
    dsimp [K]
    exact add_nonneg (by norm_num) (inv_nonneg.mpr (standardGaussianPDF_pos 0).le)
  have hvm (i : ι) : v i * m i ≤ t i := by
    simpa only [mul_comm] using integral_abs_mul_integral_sq_le_third μ (hX2 i) (hX3 i)
  have hterm (i : ι) : |v i * A i - R i| ≤
      (12 + 2 * K) * t i + 128 * β * v i := by
    have hm := mul_le_mul_of_nonneg_left (hAe i) (hv i)
    have hmt := mul_le_mul_of_nonneg_left (hvm i) (show 0 ≤ 6 + K by linarith)
    have ha : |v i * A i| = v i * |A i| := by rw [abs_mul, abs_of_nonneg (hv i)]
    have hs := abs_sub (v i * A i) (R i)
    rw [ha] at hs
    nlinarith [hRe i]
  have hid := integral_steinIndicator_residual_eq_sum μ X hX hX2 hInd hMean hsecond z
  change (∫ ω, steinIndicatorSlope z (W ω) - W ω * steinIndicator z (W ω) ∂μ) =
    ∑ i, (v i * A i - R i) at hid
  change |∫ ω, steinIndicatorSlope z (W ω) - W ω * steinIndicator z (W ω) ∂μ| ≤ _
  rw [hid]
  calc
    _ ≤ ∑ i, |v i * A i - R i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ((12 + 2 * K) * t i + 128 * β * v i) :=
      Finset.sum_le_sum (fun i _ ↦ hterm i)
    _ = (12 + 2 * K) * (∑ i, t i) + 128 * β * (∑ i, v i) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (12 + 2 * K) * β + 128 * β := by
      change (12 + 2 * K) * (∑ i, t i) + 128 * β * (∑ i, ∫ ω, X i ω ^ 2 ∂μ) ≤ _
      rw [hsecond, mul_one]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hthird (by linarith)) _
    _ = _ := by ring

/-- A normalized independent centered sum is within a universal constant times
its third absolute moment budget of the standard Gaussian in Kolmogorov distance.
[CGS11, §2.3.1; Ber41; Ess42]

**Proof sketch.** A finite third moment supplies the second moments needed by
the Stein estimates. The total third moment is positive because the second
moments sum to one. Below `1/8`, identify the CDF error with the Stein residual;
above this cutoff, use the trivial Kolmogorov bound of one. -/
lemma kolmogorovDistance_sum_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hInd : iIndepFun X μ) (hX : ∀ i, Measurable (X i))
    (hX3 : ∀ i, Integrable (fun ω ↦ |X i ω| ^ 3) μ)
    (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hsecond : (∑ i, ∫ ω, X i ω ^ 2 ∂μ) = 1) :
    kolmogorovDistance (μ.map fun ω ↦ ∑ i, X i ω) standardGaussianMeasure ≤
      (140 + 2 * (2 + (standardGaussianPDF 0)⁻¹)) *
        ∑ i, ∫ ω, |X i ω| ^ 3 ∂μ := by
  classical
  let β : ℝ := ∑ i, ∫ ω, |X i ω| ^ 3 ∂μ
  have hβ : 0 < β := sum_abs_cube_integral_pos μ hX3 hsecond
  have hX2 (i : ι) : MemLp (X i) 2 μ :=
    memLp_two_of_integrable_abs_cube μ (hX i) (hX3 i)
  have hW : Measurable (fun ω ↦ ∑ i, X i ω) :=
    Finset.measurable_sum _ (fun i _ ↦ hX i)
  letI := μ.isProbabilityMeasure_map hW.aemeasurable
  letI : IsProbabilityMeasure standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    infer_instance
  by_cases hsmall : β ≤ 1 / 8
  · apply kolmogorovDistance_le
    intro z
    rw [Measure.map_apply hW measurableSet_Iic, ← standardGaussianCDF_eq]
    change |(μ {ω | (∑ i, X i ω) ≤ z}).toReal - standardGaussianCDF z| ≤ _
    rw [← integral_steinIndicator_residual μ hW z]
    exact abs_integral_steinIndicator_residual_le μ X hX hX2 hInd hMean hX3
      hsecond hβ hsmall le_rfl z
  · calc
      _ ≤ 1 := kolmogorovDistance_le_one _ _
      _ ≤ 8 * β := by linarith
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hβ.le
        have hp := inv_nonneg.mpr (standardGaussianPDF_pos 0).le
        linarith

end BooleanAnalysis.ThresholdFunctions

