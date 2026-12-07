/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.RademacherCDF
import TCSlib.BooleanAnalysis.ThresholdFunctions.GaussianTail

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Gaussian limits of Hamming-ball moments

## Main definitions

This file introduces no definitions.

## Main results

* Pointwise convergence of distribution functions and a uniform second-moment bound give
  convergence of lower truncated first moments.
* The expectation of a Hamming-ball indicator and its correlation with the reflected
  normalized sign sum converge to the corresponding Gaussian moments.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  Proposition 5.25, for the application to normalized Hamming balls.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace BooleanAnalysis.ThresholdFunctions

/-- The lower truncated mean is the cutoff times its probability, less the
integral of the tail probabilities of the shortfall.

**Proof sketch.** The positive part of the shortfall is the signed shortfall on the lower
half-line. Apply the layer-cake formula to express its integral through the distribution
function, then subtract it from the cutoff times the lower-half-line probability. -/
private lemma integral_truncated_lower_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Integrable X μ) (a : ℝ) :
    (∫ ω in {ω | X ω ≤ a}, X ω ∂μ) =
      a * μ.real {ω | X ω ≤ a} -
        ∫ u in Set.Ioi (0 : ℝ), μ.real {ω | X ω ≤ a - u} := by
  let s : Set Ω := {ω | X ω ≤ a}
  have hs : NullMeasurableSet s μ := hX.aemeasurable.nullMeasurable measurableSet_Iic
  have hdiff : Integrable (fun ω ↦ max (a - X ω) 0) μ :=
    ((integrable_const a).sub hX).pos_part
  have hpoint : (fun ω ↦ max (a - X ω) 0) =
      s.indicator (fun ω ↦ a - X ω) := by
    funext ω
    by_cases h : X ω ≤ a
    · rw [Set.indicator_of_mem (show ω ∈ s from h), max_eq_left (sub_nonneg.mpr h)]
    · rw [Set.indicator_of_notMem (show ω ∉ s from h), max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  have hlayer := hdiff.integral_eq_integral_meas_le (ae_of_all _ fun ω ↦ le_max_right _ _)
  have hrhs : (∫ u in Set.Ioi (0 : ℝ), μ.real {ω | u ≤ max (a - X ω) 0}) =
      ∫ u in Set.Ioi (0 : ℝ), μ.real {ω | X ω ≤ a - u} := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu' : 0 < u := hu
    apply congrArg μ.real
    ext ω
    simp only [Set.mem_setOf_eq, le_max_iff, not_le.mpr hu', or_false]
    constructor <;> intro h <;> linarith
  rw [hrhs, hpoint, integral_indicator₀ hs, integral_sub (integrable_const a) hX.integrableOn]
    at hlayer
  rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm] at hlayer
  change (∫ ω in s, X ω ∂μ) = _
  linarith

/-- The real lower-tail probabilities are dominated by an integrable function
when the second moments are bounded by one.

**Proof sketch.** Use the probability bound one on a bounded interval. Farther out, the
lower-tail event implies a lower bound on the square, so Markov's inequality gives an
integrable inverse-square bound. -/
private lemma lower_tail_dominator (a : ℝ) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Set.Ioi 0) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Ω → ℝ), Integrable (fun ω ↦ X ω ^ 2) μ →
          (∫ ω, X ω ^ 2 ∂μ) ≤ 1 →
          ∀ u > 0, μ.real {ω | X ω ≤ a - u} ≤ B u := by
  let R : ℝ := max 1 (2 * |a|)
  have hR : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  let B : ℝ → ℝ := Set.indicator (Set.Ioc 0 R) (fun _ ↦ 1) +
    Set.indicator (Set.Ioi R) (fun u ↦ 4 * u ^ (-2 : ℝ))
  refine ⟨B, ?_, ?_⟩
  · apply Integrable.integrableOn
    apply Integrable.add
    · rw [integrable_indicator_iff measurableSet_Ioc]
      exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · rw [integrable_indicator_iff measurableSet_Ioi]
      exact (integrableOn_Ioi_rpow_of_lt (by norm_num) hRpos).const_mul 4
  · intro Ω _ μ _ X hX hsecond u hu
    by_cases huR : u ≤ R
    · have hmem : u ∈ Set.Ioc 0 R := ⟨hu, huR⟩
      have hnmem : u ∉ Set.Ioi R := not_lt.mpr huR
      calc
        _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = B u := by
          simp only [B, Pi.add_apply, Set.indicator_of_mem hmem,
            Set.indicator_of_notMem hnmem, add_zero, measureReal_univ_eq_one]
    · have huR' : R < u := lt_of_not_ge huR
      have ha : a ≤ u / 2 := by
        have habs := le_abs_self a
        have hR' : 2 * |a| ≤ R := le_max_right _ _
        linarith
      have hsub : {ω | X ω ≤ a - u} ⊆ {ω | (u / 2) ^ 2 ≤ X ω ^ 2} := by
        intro ω hω
        change X ω ≤ a - u at hω
        change (u / 2) ^ 2 ≤ X ω ^ 2
        have hneg : u / 2 ≤ -X ω := by linarith
        simpa only [neg_sq] using pow_le_pow_left₀ (show 0 ≤ u / 2 by positivity) hneg 2
      have hM := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun ω ↦ sq_nonneg (X ω)) hX ((u / 2) ^ 2)
      have hb : μ.real {ω | (u / 2) ^ 2 ≤ X ω ^ 2} ≤ 1 / (u / 2) ^ 2 :=
        (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hM.trans hsecond)
      refine (measureReal_mono hsub).trans (hb.trans_eq ?_)
      have hnmem : u ∉ Set.Ioc 0 R := fun h ↦ huR h.2
      simp only [B, Pi.add_apply, Set.indicator_of_mem (show u ∈ Set.Ioi R from huR'),
        Set.indicator_of_notMem hnmem, zero_add, Real.rpow_neg hu.le, Real.rpow_two]
      ring

/-- If the distribution functions converge pointwise and the second moments are bounded by one,
the lower truncated first moments converge at every cutoff.

**Proof sketch.** The cutoff term converges by distribution-function convergence. For the
integrated shortfall probabilities, use dominated convergence with the inverse-square tail bound.
-/
lemma tendsto_lower_truncated_mean
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → ℝ) {Λ : Type*} [MeasurableSpace Λ]
    {ν : Measure Λ} [IsProbabilityMeasure ν] {Y : Λ → ℝ}
    (hX : ∀ n, Integrable (X n) (μ n)) (hY : Integrable Y ν)
    (hX2 : ∀ n, Integrable (fun x ↦ X n x ^ 2) (μ n))
    (hsecond : ∀ n, (∫ x, X n x ^ 2 ∂μ n) ≤ 1)
    (hcdf : ∀ a : ℝ, Tendsto (fun n ↦ (μ n).real {x | X n x ≤ a}) atTop
      (nhds (ν.real {y | Y y ≤ a}))) (a : ℝ) :
    Tendsto (fun n ↦ ∫ x in {x | X n x ≤ a}, X n x ∂μ n) atTop
      (nhds (∫ y in {y | Y y ≤ a}, Y y ∂ν)) := by
  obtain ⟨B, hB, hbound⟩ := lower_tail_dominator a
  have hshortfall : Tendsto (fun n ↦ ∫ u in Set.Ioi (0 : ℝ),
      (μ n).real {x | X n x ≤ a - u}) atTop
      (nhds (∫ u in Set.Ioi (0 : ℝ), ν.real {y | Y y ≤ a - u})) := by
    refine tendsto_integral_of_dominated_convergence B (fun n ↦ ?_) hB
      (fun n ↦ ?_) (ae_of_all _ fun u ↦ hcdf (a - u))
    · apply Measurable.aestronglyMeasurable
      apply Antitone.measurable
      intro u v huv
      exact measureReal_mono fun x hx ↦ le_trans hx (sub_le_sub_left huv _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hbound _ _ (hX2 n) (hsecond n) u hu
  rw [integral_truncated_lower_eq hY a]
  exact ((hcdf a).const_mul a |>.sub hshortfall).congr fun n ↦
    (integral_truncated_lower_eq (hX n) a).symm

/-- The uniform product law used for the cube expectations. -/
private noncomputable def hammingCubeMeasure (n : ℕ) : Measure (BoolCube n) :=
  Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure

private instance (n : ℕ) : IsProbabilityMeasure (hammingCubeMeasure n) := by
  delta hammingCubeMeasure
  infer_instance

/-- Reflecting the normalized sign sum turns the Hamming ball into a lower half-line. -/
private noncomputable def hammingLowerSum (n : ℕ) (x : BoolCube n) : ℝ :=
  -(∑ i, boolToSign (x i)) / Real.sqrt n

private lemma hammingLowerSum_eq (n : ℕ) (x : BoolCube n) :
    hammingLowerSum n x = ∑ i : Fin n, (-1 / Real.sqrt n) * boolToSign (x i) := by
  rw [hammingLowerSum, ← Finset.mul_sum]
  ring

private lemma hammingCoefficients_sq_sum {n : ℕ} (hn : 0 < n) :
    ∑ _ : Fin n, (-1 / Real.sqrt (n : ℝ)) ^ 2 = 1 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  simp only [div_pow, neg_sq, one_pow, Real.sq_sqrt hn'.le, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel hn'.ne'

/-- The reflected normalized sign sum has second moment one in positive dimension. -/
private lemma hammingLowerSum_second_moment {n : ℕ} (hn : 0 < n) :
    (∫ x, hammingLowerSum n x ^ 2 ∂hammingCubeMeasure n) = 1 := by
  simp only [hammingLowerSum_eq]
  let c : ℝ := -1 / Real.sqrt n
  change (∫ x, (∑ i : Fin n, c * boolToSign (x i)) ^ 2
    ∂(Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)) = 1
  rw [integral_sq_sum_of_independent_centered _
    (fun (i : Fin n) (x : BoolCube n) ↦ c * boolToSign (x i))
    (fun i ↦ measurable_weighted_uniformBoolCoordinate c i)
    (fun i ↦ memLp_weighted_uniformBoolCoordinate c i 2)
    (iIndepFun_weighted_uniformBoolCoordinate fun _ ↦ c)
    (fun i ↦ integral_weighted_uniformBoolCoordinate c i)]
  simpa only [integral_sq_weighted_uniformBoolCoordinate] using hammingCoefficients_sq_sum hn

/-- Berry–Esseen gives pointwise cdf convergence for the reflected normalized sign sum. -/
private lemma hammingLowerSum_cdf_tendsto (a : ℝ) :
    Tendsto (fun n : ℕ ↦ (hammingCubeMeasure (n + 1)).real
      {x | hammingLowerSum (n + 1) x ≤ a}) atTop (nhds (standardGaussianCDF a)) := by
  let K : ℝ := 140 + 2 * (2 + (standardGaussianPDF 0)⁻¹)
  have hbound (n : ℕ) :
      |(hammingCubeMeasure (n + 1)).real {x | hammingLowerSum (n + 1) x ≤ a} -
        standardGaussianCDF a| ≤ K * (1 / Real.sqrt (↑(n + 1) : ℝ)) := by
    rw [hammingCubeMeasure]
    simp only [hammingLowerSum_eq]
    exact rademacher_cdf_error_le (fun _ : Fin (n + 1) ↦ -1 / Real.sqrt ↑(n + 1))
      (hammingCoefficients_sq_sum (Nat.succ_pos n)) (fun _ ↦ by
        rw [abs_div, abs_neg, abs_one, abs_of_nonneg (Real.sqrt_nonneg _)]) a
  have hdim : Tendsto (fun n : ℕ ↦ (↑(n + 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hroot : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (↑(n + 1) : ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_apply, Real.sqrt_inv, Real.sqrt_zero, one_div] using
      (tendsto_inv_atTop_zero.comp hdim).sqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun n ↦ norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hbound)
    (by simpa only [mul_zero] using hroot.const_mul K)

private lemma integral_Iic_id_standardGaussian (a : ℝ) :
    (∫ x in Set.Iic a, x ∂standardGaussianMeasure) = -standardGaussianPDF a := by
  rw [← integral_indicator measurableSet_Iic, standardGaussianMeasure_eq,
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_Iic_id_mul_standardGaussianPDF, ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ Set.Iic a
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, smul_eq_mul, mul_comm]
    rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_eq_mul, mul_zero]

private lemma hammingLowerSum_truncated_tendsto (a : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ x in {x | hammingLowerSum (n + 1) x ≤ a},
      hammingLowerSum (n + 1) x ∂hammingCubeMeasure (n + 1))
      atTop (nhds (-standardGaussianPDF a)) := by
  letI : IsProbabilityMeasure standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    infer_instance
  have hnormal : Integrable (fun x : ℝ ↦ x) standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    exact (memLp_id_gaussianReal 1).integrable le_rfl
  rw [← integral_Iic_id_standardGaussian]
  apply tendsto_lower_truncated_mean (fun n ↦ hammingCubeMeasure (n + 1))
    (fun n ↦ hammingLowerSum (n + 1)) (fun _ ↦ Integrable.of_finite) hnormal
    (fun _ ↦ Integrable.of_finite)
    (fun n ↦ (hammingLowerSum_second_moment (Nat.succ_pos n)).le)
  intro u
  change Tendsto _ _ (nhds ((standardGaussianMeasure (Set.Iic u)).toReal))
  rw [← standardGaussianCDF_eq]
  exact hammingLowerSum_cdf_tendsto u

private lemma hammingBallIndicator_eq_lower (n : ℕ) (t : ℝ) (x : BoolCube n) :
    hammingBallIndicator n t x = if hammingLowerSum n x ≤ -t then 1 else 0 := by
  change (if t ≤ (∑ i, boolToSign (x i)) / Real.sqrt n then 1 else 0) = _
  simp only [hammingLowerSum, neg_div, neg_le_neg_iff]

private lemma expect_hammingBallIndicator_eq_measure (n : ℕ) (t : ℝ) :
    expect (hammingBallIndicator n t) =
      (hammingCubeMeasure n).real {x | hammingLowerSum n x ≤ -t} := by
  rw [← GaussianSpace.integral_uniformBool_pi_eq_expect]
  change (∫ x, hammingBallIndicator n t x ∂hammingCubeMeasure n) = _
  have hs : MeasurableSet {x | hammingLowerSum n x ≤ -t} :=
    (measurable_of_finite (hammingLowerSum n)) measurableSet_Iic
  rw [← integral_indicator_one hs]
  apply integral_congr_ae
  filter_upwards with x
  rw [hammingBallIndicator_eq_lower, Set.indicator_apply]
  rfl

private lemma expect_hammingBallIndicator_mul_lowerSum (n : ℕ) (t : ℝ) :
    expect (fun x ↦ hammingBallIndicator n t x * hammingLowerSum n x) =
      ∫ x in {x | hammingLowerSum n x ≤ -t}, hammingLowerSum n x ∂hammingCubeMeasure n := by
  have hs : MeasurableSet {x | hammingLowerSum n x ≤ -t} :=
    (measurable_of_finite (hammingLowerSum n)) measurableSet_Iic
  rw [← integral_indicator hs, ← GaussianSpace.integral_uniformBool_pi_eq_expect]
  apply integral_congr_ae
  filter_upwards with x
  rw [hammingBallIndicator_eq_lower, Set.indicator_apply]
  by_cases hx : hammingLowerSum n x ≤ -t <;> simp [hx]

/-- The expectation of a normalized Hamming-ball indicator converges to the Gaussian upper
tail at the same cutoff, including cube points on the boundary. [OD14, Prop. 5.25] -/
lemma expect_hammingBallIndicator_tendsto (t : ℝ) :
    Tendsto (fun n : ℕ ↦ expect (hammingBallIndicator n t)) atTop
      (nhds (standardGaussianTail t)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [← expect_hammingBallIndicator_eq_measure, standardGaussianCDF_neg] using
    hammingLowerSum_cdf_tendsto (-t)

/-- The correlation of the Hamming-ball indicator with the reflected normalized sign sum
converges to the negative Gaussian density at the cutoff. [OD14, Prop. 5.25]

**Proof sketch.** Reflection expresses the correlation as a lower truncated first moment.
The reflected sums have convergent cdfs and unit second moments, so their truncated moments
converge to the Gaussian one. Integrating the derivative of the Gaussian density gives its value.
-/
lemma expect_hammingBallIndicator_mul_reflected_sum_tendsto (t : ℝ) :
    Tendsto (fun n : ℕ ↦ expect (fun x ↦ hammingBallIndicator n t x *
      ∑ i : Fin n, (-1 / Real.sqrt n) * boolToSign (x i))) atTop
      (nhds (-standardGaussianPDF t)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := hammingLowerSum_truncated_tendsto (-t)
  simp only [← expect_hammingBallIndicator_mul_lowerSum] at h
  simpa only [hammingLowerSum_eq, standardGaussianPDF_neg] using h

end BooleanAnalysis.ThresholdFunctions
