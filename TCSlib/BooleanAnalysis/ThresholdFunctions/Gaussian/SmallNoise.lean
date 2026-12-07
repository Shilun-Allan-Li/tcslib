/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MaskedComparison
set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Small-noise window estimates for masked Rademacher sums

## Main definitions

This file introduces no definitions.

## Main results

* `independent_gaussian_window_probability_le`: a random-window bound when
  the tested variable is close in cdf to a scaled Gaussian.
* `masked_rademacher_small_window_le`: when one masked coefficient class has
  squared mass at least one quarter, the probability that its sum lies inside
  the other sum's absolute-value window is bounded by the other class's
  standard deviation plus the regularity error.

Both complementary mask orientations are covered by the Boolean parameter.
The estimates use closed windows and therefore also bound strict crossing
events without requiring any assumptions about ties.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*,
  Cambridge University Press, 2014, §5.2, the normal approximation step in
  the stability bound for regular linear threshold functions.
-/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace BooleanAnalysis.ThresholdFunctions
/-- A centered Gaussian of standard deviation `σ > 0` assigns at most
`φ(0) * (b-a) / σ` mass to a closed interval `[a,b]`.
[OD14, §5.2] -/
lemma scaled_standardGaussianMeasure_Icc_le {σ : ℝ} (hσ : 0 < σ)
    {a b : ℝ} (hab : a ≤ b) :
    ((standardGaussianMeasure.map (fun z : ℝ => σ*z)) (Icc a b)).toReal ≤
      (standardGaussianPDF 0 / σ) * (b-a) := by
  have he : (fun z : ℝ => σ*z) ⁻¹' Icc a b = Icc (a/σ) (b/σ) := by
    ext x
    simp only [mem_preimage, mem_Icc]
    exact ⟨fun h => ⟨(div_le_iff₀ hσ).mpr (by nlinarith [h.1]),
      (le_div_iff₀ hσ).mpr (by nlinarith [h.2])⟩,
      fun h => ⟨by have := (div_le_iff₀ hσ).mp h.1; nlinarith,
        by have := (le_div_iff₀ hσ).mp h.2; nlinarith⟩⟩
  have hm : Measurable (fun z : ℝ => σ*z) := measurable_id.const_mul σ
  rw [Measure.map_apply hm measurableSet_Icc, he]
  calc
    _ ≤ standardGaussianPDF 0 * (b/σ-a/σ) :=
      standardGaussianMeasure_Icc_le (div_le_div_of_nonneg_right hab hσ.le)
    _ = _ := by ring

/-- For independent real variables `X,Y`, if the cdf of `Y` differs by at
most `δ` from a Gaussian of positive standard deviation `σ`, then
`P(|Y| ≤ |X|) ≤ (2φ(0)/σ) E|X| + 2δ`. [OD14, §5.2]

**Proof sketch.** The scalar interval comparison bounds the mass of every
closed interval under `Y` by the corresponding Gaussian mass plus `2δ`.
The Gaussian density bound makes this affine in the interval length.
Apply the independent random-window estimate. -/
lemma independent_gaussian_window_probability_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ)
    (hXi : Integrable X μ) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (hCDF : ∀ t : ℝ, |(μ {ω | Y ω ≤ t}).toReal-standardGaussianCDF (t/σ)| ≤ δ) :
    (μ {ω | |Y ω| ≤ |X ω|}).toReal ≤
      (2*standardGaussianPDF 0/σ)*(∫ ω, |X ω| ∂μ)+2*δ := by
  let ν := standardGaussianMeasure.map (fun z : ℝ => σ*z)
  letI : IsProbabilityMeasure standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    infer_instance
  letI : IsProbabilityMeasure ν :=
    standardGaussianMeasure.isProbabilityMeasure_map (measurable_id.const_mul σ).aemeasurable
  letI := μ.isProbabilityMeasure_map hY.aemeasurable
  have hCDF' (t : ℝ) : |((μ.map Y) (Iic t)).toReal-(ν (Iic t)).toReal| ≤ δ := by
    rw [Measure.map_apply hY measurableSet_Iic]
    change |(μ {ω | Y ω ≤ t}).toReal-
      ((standardGaussianMeasure.map (fun z : ℝ => σ*z)) (Iic t)).toReal| ≤ δ
    rw [scaled_standardGaussian_cdf hσ]
    exact hCDF t
  have hBound (a b : ℝ) (hab : a ≤ b) :
      (μ {ω | Y ω ∈ Icc a b}).toReal ≤
        (standardGaussianPDF 0/σ)*(b-a)+2*δ := by
    have he := abs_measureReal_Icc_sub_le_of_Iic hδ hCDF' hab
    rw [Measure.map_apply hY measurableSet_Icc] at he
    have hν := scaled_standardGaussianMeasure_Icc_le hσ hab
    have hh := (abs_le.mp he).2
    dsimp only [ν] at hh
    change (μ (Y ⁻¹' Icc a b)).toReal ≤ _
    linarith
  have h := independent_random_window_probability_le μ hX hY hInd hXi hBound 0
  simp only [sub_zero] at h
  exact h.trans_eq (by ring)

/-- If one mask class has squared coefficient mass at least one quarter,
then the probability that its weighted-sign sum is no larger in absolute
value than the complementary sum is at most four times the Gaussian density
at zero times the complementary standard deviation, plus four times the
universal Berry--Esseen constant times the coefficient bound.
[OD14, §5.2], with explicit coarse constants and either mask orientation.

**Proof sketch.** The large class has standard deviation at least one half.
Its scalar normal approximation and independence from the other class give
the Gaussian random-window bound. Cauchy--Schwarz bounds the complementary
sum's first absolute moment by its standard deviation. Bound the two inverse
large-class scales by two. -/
lemma masked_rademacher_small_window_le {n : ℕ} (a : Fin n → ℝ)
    (mask : BoolCube n) (b : Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (hregular : ∀ i, |a i| ≤ ε)
    (hlarge : (1/4 : ℝ) ≤ ∑ i, if mask i = b then a i ^ 2 else 0) :
    ((Measure.pi fun _ : Fin n => (PMF.uniformOfFintype Bool).toMeasure)
      {x : BoolCube n | |maskedRademacherSum a mask b x| ≤
        |maskedRademacherSum a mask (!b) x|}).toReal ≤
      4*standardGaussianPDF 0*
        Real.sqrt (∑ i, if mask i = !b then a i ^ 2 else 0) +
      4*(140 + 2*(2+(standardGaussianPDF 0)⁻¹))*ε := by
  let μ := Measure.pi fun _ : Fin n => (PMF.uniformOfFintype Bool).toMeasure
  let L : ℝ := ∑ i, if mask i = b then a i ^ 2 else 0
  let σ := Real.sqrt L
  let B : ℝ := 140 + 2*(2+(standardGaussianPDF 0)⁻¹)
  have hL : 0 ≤ L := by change 0 ≤ ∑ i, if mask i = b then a i ^ 2 else 0; linarith
  have hσsq : σ ^ 2 = L := Real.sq_sqrt hL
  have hσlo : (1/2 : ℝ) ≤ σ := by
    have hs : 0 ≤ σ := Real.sqrt_nonneg _
    change (1/4 : ℝ) ≤ L at hlarge
    nlinarith
  have hσ : 0 < σ := by linarith
  have hB : 0 ≤ B := by
    have := (standardGaussianPDF_pos 0).le
    dsimp only [B]
    positivity
  have hInd : IndepFun (maskedRademacherSum a mask (!b)) (maskedRademacherSum a mask b) μ := by
    cases b
    · exact (indepFun_maskedRademacherSum a mask).symm
    · exact indepFun_maskedRademacherSum a mask
  have hCDF (t : ℝ) :
      |(μ {x | maskedRademacherSum a mask b x ≤ t}).toReal-
        standardGaussianCDF (t/σ)| ≤ B*(ε/σ) :=
    masked_rademacher_cdf_error_le a mask b hε hσ hσsq.symm hregular t
  have h := independent_gaussian_window_probability_le μ
    (measurable_maskedRademacherSum a mask (!b)) (measurable_maskedRademacherSum a mask b)
    hInd ((memLp_maskedRademacherSum a mask (!b) 2).integrable (by norm_num))
    hσ (mul_nonneg hB (div_nonneg hε hσ.le)) hCDF
  have hmoment := integral_abs_le_sqrt_integral_sq μ (memLp_maskedRademacherSum a mask (!b) 2)
  rw [integral_sq_maskedRademacherSum] at hmoment
  have hφ := (standardGaussianPDF_pos 0).le
  have hcoef : 2*standardGaussianPDF 0/σ ≤ 4*standardGaussianPDF 0 := by
    apply (div_le_iff₀ hσ).mpr
    nlinarith
  have hεdiv : ε/σ ≤ 2*ε := by
    apply (div_le_iff₀ hσ).mpr
    nlinarith
  calc
    _ ≤ (2*standardGaussianPDF 0/σ)*
        (∫ x, |maskedRademacherSum a mask (!b) x| ∂μ)+2*(B*(ε/σ)) := h
    _ ≤ (2*standardGaussianPDF 0/σ)*
        Real.sqrt (∑ i, if mask i = !b then a i ^ 2 else 0)+2*(B*(ε/σ)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hmoment (by positivity)) _
    _ ≤ (4*standardGaussianPDF 0)*
        Real.sqrt (∑ i, if mask i = !b then a i ^ 2 else 0)+2*(B*(2*ε)) :=
      add_le_add (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεdiv hB) (by norm_num))
    _ = _ := by dsimp only [B]; ring

end BooleanAnalysis.ThresholdFunctions

