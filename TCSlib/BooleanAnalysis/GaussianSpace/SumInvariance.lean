/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.Invariance.Smoothing
import TCSlib.BooleanAnalysis.GaussianSpace.SumInvariance.Replacement
import TCSlib.BooleanAnalysis.GaussianSpace.SumInvariance.Moments
import TCSlib.BooleanAnalysis.GaussianSpace.SumInvariance.Smoothing
import TCSlib.BooleanAnalysis.GaussianSpace.SumInvariance.Lipschitz
import TCSlib.BooleanAnalysis.GaussianSpace.SumInvariance.Distribution
import TCSlib.BooleanAnalysis.GaussianSpace.SumInvariance.BerryEsseen
import TCSlib.BooleanAnalysis.ThresholdFunctions.GaussianBasics

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Invariance for sums and scalar distribution comparison

## Main definitions

* `thirdMomentSum`: the third absolute moment budget of a finite family.
* `MatchesSumMoments`: independent families with finite third moments and matching
  first and second moments, allowing different probability spaces.
* `levyDistance`: the one-dimensional Lévy distance defined by shifted CDF inequalities.

## Main results

* `sum_invariance`: third-order comparison of matching-moment sums.
* `variant_berryEsseen`: smooth-test normal approximation with the sharp Gaussian moment.
* `exists_smooth_lipschitz_approximation`: one C∞ approximation controlling all derivatives.
* `sum_invariance_lipschitz`: cube-root comparison for Lipschitz tests.
* `sum_invariance_levy`: fourth-root Lévy comparison.
* `berryEsseen_quarter_power`: fourth-root Kolmogorov comparison with a Gaussian.

## Contents

* `SumInvariance.Replacement`: one-coordinate and hybrid sum comparison.
* `SumInvariance.Moments`: second-to-third moment comparison and exact Gaussian moment.
* `SumInvariance.Smoothing`: smooth bump convolution at all derivative orders.
* `SumInvariance.Lipschitz`: transfer from smooth tests to Lipschitz tests.
* `SumInvariance.Distribution`: cutoff-based shifted CDF comparison.
* `SumInvariance.BerryEsseen`: classical comparison for almost everywhere measurable inputs.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.5, pp. 351–357.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

namespace BooleanAnalysis.GaussianSpace

open ThresholdFunctions

/-- The third absolute moment budget of a finite input family.
[OD14, §11.5, Berry–Esseen and sum invariance principles] -/
noncomputable def thirdMomentSum {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Fin n → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  ∑ i, ∫ ω, |X i ω| ^ 3 ∂μ

/-- The third-moment budget is the sum of the coordinatewise third absolute moments. -/
lemma thirdMomentSum_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Fin n → Ω → ℝ) (μ : Measure Ω) :
    thirdMomentSum X μ = ∑ i, ∫ ω, |X i ω| ^ 3 ∂μ := by
  rfl

/-- Every third absolute moment budget is nonnegative. -/
lemma thirdMomentSum_nonneg {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Fin n → Ω → ℝ) (μ : Measure Ω) : 0 ≤ thirdMomentSum X μ :=
  (by
  rw [thirdMomentSum_eq]
  exact Finset.sum_nonneg fun i _ => integral_nonneg fun ω => by positivity
)

/-- Two independent input families have matching first and second moments and finite
third absolute moments. The families may live on different probability spaces;
independence between the two families is unnecessary. [OD14, §11.5, sum invariance] -/
structure MatchesSumMoments {n : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (X : Fin n → Ω → ℝ) (Y : Fin n → Ξ → ℝ)
    (μ : Measure Ω) (ν : Measure Ξ) : Prop where
  /-- The first family is independent. -/
  independent_left : iIndepFun X μ
  /-- The second family is independent. -/
  independent_right : iIndepFun Y ν
  /-- Finite third moments for the first family. -/
  memLp_left : ∀ i, MemLp (X i) 3 μ
  /-- Finite third moments for the second family. -/
  memLp_right : ∀ i, MemLp (Y i) 3 ν
  /-- Matching means; no zero-mean assumption is imposed. -/
  first : ∀ i, (∫ ω, X i ω ∂μ) = ∫ ω, Y i ω ∂ν
  /-- Matching second moments; no normalization is imposed. -/
  second : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) = ∫ ω, Y i ω ^ 2 ∂ν

/-- The one-dimensional Lévy distance between probability laws is the infimum of
nonnegative shifts making their CDFs sandwich one another. This is the source's
CDF metric, distinct from the general-space Lévy–Prokhorov metric.
[OD14, Cor. 11.61 and §11.6, Cor. 11.70]
The formula is total on measures; its intended domain is probability measures. -/
noncomputable def levyDistance (μ ν : Measure ℝ) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ ∀ u : ℝ,
    (ν (Set.Iic (u - ε))).toReal - ε ≤ (μ (Set.Iic u)).toReal ∧
      (μ (Set.Iic u)).toReal ≤ (ν (Set.Iic (u + ε))).toReal + ε}

/-- Matching first and second moments give a third-order comparison for sums with
the exact Taylor constant `C/6`. [OD14, §11.5, Invariance Principle for Sums]

**Proof sketch.** Independently couple the two families and replace one coordinate
at a time. Taylor-expand the test to order two; the matching moments cancel those
terms. Bound the cubic remainders and sum them along the replacement sequence. -/
theorem sum_invariance {n : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Fin n → Ω → ℝ) (Y : Fin n → Ξ → ℝ) (hXY : MatchesSumMoments X Y μ ν)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 3 ψ) (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀ t, |iteratedDeriv 3 ψ t| ≤ C) :
    |(∫ ω, ψ (∑ i, X i ω) ∂μ) - (∫ ω, ψ (∑ i, Y i ω) ∂ν)| ≤
      (C / 6) * (thirdMomentSum X μ + thirdMomentSum Y ν) := (by
  classical
  obtain ⟨κ, hκ, Z, hIZ, hL, hR⟩ := Invariance.independent_input_coupling X Y
    (fun i => (hXY.memLp_left i).aemeasurable)
    (fun i => (hXY.memLp_right i).aemeasurable)
  letI := hκ
  have hZ : ∀ j, MemLp (Z j) 3 κ := by
    intro j
    cases j with
    | inl i => exact (hL i).memLp_snd (hXY.memLp_left i)
    | inr i => exact (hR i).memLp_snd (hXY.memLp_right i)
  have hsumL := Invariance.identDistrib_of_independent_coordinates X (fun i => Z (Sum.inl i))
    hXY.independent_left (iIndepFun.precomp Sum.inl_injective hIZ) hL
  have hsumR := Invariance.identDistrib_of_independent_coordinates Y (fun i => Z (Sum.inr i))
    hXY.independent_right (iIndepFun.precomp Sum.inr_injective hIZ) hR
  have htest : Measurable (fun z : Fin n → ℝ => ψ (∑ i, z i)) :=
    hψ.continuous.measurable.comp (by fun_prop)
  have hm (i : Fin n) :
      (∫ ω, Z (Sum.inl i) ω ∂κ) = ∫ ω, Z (Sum.inr i) ω ∂κ := by
    rw [← (hL i).integral_eq, ← (hR i).integral_eq]
    exact hXY.first i
  have hs (i : Fin n) :
      (∫ ω, Z (Sum.inl i) ω ^ 2 ∂κ) = ∫ ω, Z (Sum.inr i) ω ^ 2 ∂κ :=
    ((hL i).comp (show Measurable (fun t : ℝ => t ^ 2) by fun_prop)).integral_eq.symm.trans
      ((hXY.second i).trans
        ((hR i).comp (show Measurable (fun t : ℝ => t ^ 2) by fun_prop)).integral_eq)
  have hbudgetL : (∑ i, ∫ ω, |Z (Sum.inl i) ω| ^ 3 ∂κ) = thirdMomentSum X μ := by
    apply Finset.sum_congr rfl
    intro i _
    exact ((hL i).comp (show Measurable (fun t : ℝ => |t| ^ 3) by fun_prop)).integral_eq.symm
  have hbudgetR : (∑ i, ∫ ω, |Z (Sum.inr i) ω| ^ 3 ∂κ) = thirdMomentSum Y ν := by
    apply Finset.sum_congr rfl
    intro i _
    exact ((hR i).comp (show Measurable (fun t : ℝ => |t| ^ 3) by fun_prop)).integral_eq.symm
  have eL := (hsumL.comp htest).integral_eq
  have eR := (hsumR.comp htest).integral_eq
  simp only [Function.comp_apply] at eL eR
  rw [eL, eR]
  simpa only [hbudgetL, hbudgetR] using
    Invariance.sum_invariance_of_independent_pair Z hIZ hZ hm hs ψ hψ C hderiv
)

/-- A centered variance-one family has an independent Gaussian comparison with
matching moments and controlled total third absolute moment.
[OD14, §11.5, proof of Variant Berry–Esseen]

**Proof sketch.** Multiply independent standard Gaussian coordinates by the
square roots of the original second moments. Their squared coefficients sum to
one, so their sum is standard Gaussian. Scale the exact Gaussian third moment
and compare each second-moment norm to its third-moment norm. -/
private theorem exists_gaussian_sum_comparison
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Fin n → Ω → ℝ)
    (hI : iIndepFun X μ) (hX : ∀ i, MemLp (X i) 3 μ)
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hvar : (∑ i, ∫ ω, X i ω ^ 2 ∂μ) = 1) :
    ∃ Y : Fin n → (Fin n → ℝ) → ℝ,
      MatchesSumMoments X Y μ (Measure.pi fun _ : Fin n => standardGaussianMeasure) ∧
      (Measure.pi fun _ : Fin n => standardGaussianMeasure).map (fun z => ∑ i, Y i z) =
        standardGaussianMeasure ∧
      thirdMomentSum Y (Measure.pi fun _ : Fin n => standardGaussianMeasure) ≤
        (2 * Real.sqrt (2 / Real.pi)) * thirdMomentSum X μ :=
  (by
  classical
  letI : IsProbabilityMeasure standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    infer_instance
  let γ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => standardGaussianMeasure
  let a (i : Fin n) := Real.sqrt (∫ ω, X i ω ^ 2 ∂μ)
  let Y : Fin n → (Fin n → ℝ) → ℝ := fun i z => a i * z i
  have ha (i : Fin n) : 0 ≤ a i := Real.sqrt_nonneg _
  have ha2 (i : Fin n) : a i ^ 2 = ∫ ω, X i ω ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)
  have hsum : ∑ i, a i ^ 2 = 1 := by simpa only [ha2] using hvar
  have hcoord (i : Fin n) : IdentDistrib (fun x : ℝ => x) (fun z : Fin n → ℝ => z i)
      standardGaussianMeasure γ :=
    ⟨measurable_id.aemeasurable, (measurable_pi_apply i).aemeasurable, by
      change standardGaussianMeasure.map id = _
      rw [Measure.map_id]
      exact (measurePreserving_eval (fun _ : Fin n => standardGaussianMeasure) i).map_eq.symm⟩
  have hg : MemLp (fun x : ℝ => x) 3 standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    exact memLp_id_gaussianReal' 3 (by norm_num)
  have hY (i : Fin n) : MemLp (Y i) 3 γ := ((hcoord i).memLp_snd hg).const_mul (a i)
  have hYm (i : Fin n) : (∫ z, Y i z ∂γ) = 0 := by
    change (∫ z, a i * z i ∂γ) = 0
    rw [integral_const_mul, ← (hcoord i).integral_eq]
    have hm : (∫ z : ℝ, z ∂standardGaussianMeasure) = 0 := by
      rw [standardGaussianMeasure_eq]
      exact integral_id_gaussianReal
    rw [hm, mul_zero]
  have hY2 (i : Fin n) : (∫ z, Y i z ^ 2 ∂γ) = ∫ ω, X i ω ^ 2 ∂μ := by
    change (∫ z, (a i * z i) ^ 2 ∂γ) = _
    simp only [mul_pow, integral_const_mul]
    have he := ((hcoord i).comp (show Measurable (fun z : ℝ => z ^ 2) by fun_prop)).integral_eq
    simp only [Function.comp_apply] at he
    rw [← he, integral_second_standardGaussian, mul_one, ha2]
  have hY3 (i : Fin n) : (∫ z, |Y i z| ^ 3 ∂γ) =
      a i ^ 3 * (2 * Real.sqrt (2 / Real.pi)) := by
    change (∫ z, |a i * z i| ^ 3 ∂γ) = _
    simp only [abs_mul, abs_of_nonneg (ha i), mul_pow, integral_const_mul]
    have he := ((hcoord i).comp (show Measurable (fun z : ℝ => |z| ^ 3) by fun_prop)).integral_eq
    simp only [Function.comp_apply] at he
    rw [← he, integral_abs_cube_standardGaussian]
  have hIY : iIndepFun Y γ :=
    (iIndepFun_pi (μ := fun _ : Fin n => standardGaussianMeasure)
      (X := fun _ : Fin n => (id : ℝ → ℝ))) (fun _ => measurable_id.aemeasurable) |>.comp
        (fun i x => a i * x) (fun i => by fun_prop)
  have hmatches : MatchesSumMoments X Y μ γ :=
    ⟨hI, hIY, hX, hY, fun i => (hmean i).trans (hYm i).symm, fun i => (hY2 i).symm⟩
  have hbudget : thirdMomentSum Y γ ≤
      (2 * Real.sqrt (2 / Real.pi)) * thirdMomentSum X μ := by
    change (∑ i, ∫ z, |Y i z| ^ 3 ∂γ) ≤ _ * ∑ i, ∫ ω, |X i ω| ^ 3 ∂μ
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hY3, mul_comm (a i ^ 3)]
    exact mul_le_mul_of_nonneg_left
      (Invariance.sqrt_second_moment_cubed_le_third (hX i)) (by positivity)
  exact ⟨Y, hmatches, (measurePreserving_gaussianProjection a hsum).map_eq, hbudget⟩
)

/-- A centered variance-one sum is close to a standard Gaussian under a C³ test,
with the exact constant from the third absolute Gaussian moment.
[OD14, §11.5, Variant Berry–Esseen Theorem, equation (11.28)]

**Proof sketch.** Compare each summand to an independent Gaussian of the same
variance using sum invariance. Bound the sum of Gaussian third moments by
`2 sqrt(2/π)` times the original third-moment budget using monotonicity of norms. -/
theorem variant_berryEsseen {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Fin n → Ω → ℝ)
    (hI : iIndepFun X μ) (hX : ∀ i, MemLp (X i) 3 μ)
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hvar : (∑ i, ∫ ω, X i ω ^ 2 ∂μ) = 1)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 3 ψ) (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀ t, |iteratedDeriv 3 ψ t| ≤ C) :
    |(∫ ω, ψ (∑ i, X i ω) ∂μ) - (∫ z, ψ z ∂standardGaussianMeasure)| ≤
      ((1 + 2 * Real.sqrt (2 / Real.pi)) / 6) * C * thirdMomentSum X μ := (by
  classical
  letI : IsProbabilityMeasure standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    infer_instance
  obtain ⟨Y, hmatches, hlaw, hbudget⟩ :=
    exists_gaussian_sum_comparison X hI hX hmean hvar
  let γ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => standardGaussianMeasure
  have he := integral_map (μ := γ) (φ := fun z => ∑ i, Y i z) (f := ψ)
    (memLp_finset_sum Finset.univ (fun i _ => hmatches.memLp_right i)).aemeasurable
    hψ.continuous.aestronglyMeasurable
  rw [hlaw] at he
  have h := sum_invariance X Y hmatches ψ hψ C hC hderiv
  rw [← he] at h
  calc
    _ ≤ (C / 6) * (thirdMomentSum X μ + thirdMomentSum Y γ) := h
    _ ≤ (C / 6) * (thirdMomentSum X μ +
        (2 * Real.sqrt (2 / Real.pi)) * thirdMomentSum X μ) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hbudget _) (by positivity)
    _ = _ := by ring
)

/-- Every Lipschitz real function has a single smooth approximation controlling
all positive derivative orders; the constants depend only on the order.
[OD14, Prop. 11.58] This is the full C∞ statement, supplementing the existing C⁴
interval-average construction used in the proved invariance theorem.

**Proof sketch.** Convolve with a fixed normalized smooth bump and rescale to
width `η`. Its support bounds the approximation error. Transfer derivatives to
the kernel and bound the next derivative by the Lipschitz constant of the
preceding derivative convolution. -/
theorem exists_smooth_lipschitz_approximation :
    ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
      ∀ (c : ℝ≥0) (ψ : ℝ → ℝ), LipschitzWith c ψ → ∀ η : ℝ, 0 < η →
        ∃ ψs : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψs ∧
          (∀ t, |ψ t - ψs t| ≤ (c : ℝ) * η) ∧
          ∀ k : ℕ, 1 ≤ k → ∀ t,
            |iteratedDeriv k ψs t| ≤ C k * (c : ℝ) / η ^ (k - 1) := (by
  exact Invariance.exists_smooth_lipschitz_approximation
)

/-- A Lipschitz test compares matching-moment sums at cube-root error in their
third-moment budget, with a universal constant. [OD14, Cor. 11.59]

**Proof sketch.** Smooth the test at width the cube root of the moment budget,
apply sum invariance, and add the two uniform approximation errors. Treat zero
budget by taking arbitrarily small positive smoothing widths. -/
theorem sum_invariance_lipschitz :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} {Ω Ξ : Type*}
      [MeasurableSpace Ω] [MeasurableSpace Ξ]
      (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (X : Fin n → Ω → ℝ) (Y : Fin n → Ξ → ℝ), MatchesSumMoments X Y μ ν →
      ∀ (c : ℝ≥0) (ψ : ℝ → ℝ), LipschitzWith c ψ →
        |(∫ ω, ψ (∑ i, X i ω) ∂μ) - (∫ ω, ψ (∑ i, Y i ω) ∂ν)| ≤
          K * (c : ℝ) * (thirdMomentSum X μ + thirdMomentSum Y ν) ^ (1 / 3 : ℝ) := (by
  obtain ⟨K, hK, hbound⟩ := Invariance.exists_lipschitz_expectation_bound_of_third_derivative
  refine ⟨K, hK, ?_⟩
  intro n Ω Ξ _ _ μ ν _ _ X Y hXY c ψ hψ
  have hB : 0 ≤ thirdMomentSum X μ + thirdMomentSum Y ν := by
    change 0 ≤ (∑ i, ∫ ω, |X i ω| ^ 3 ∂μ) + ∑ i, ∫ ω, |Y i ω| ^ 3 ∂ν
    exact add_nonneg
      (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => by positivity)
      (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => by positivity)
  refine hbound μ ν
    (memLp_finset_sum Finset.univ (fun i _ => hXY.memLp_left i))
    (memLp_finset_sum Finset.univ (fun i _ => hXY.memLp_right i))
    _ hB ?_ c ψ hψ
  intro φ hφ C hC hderiv
  exact (sum_invariance X Y hXY φ hφ C hC hderiv).trans
    (mul_le_mul_of_nonneg_right (by linarith) hB)
)

/-- Bidirectional shifted CDF estimates with cubic scale error imply a
fourth-root Lévy bound. [OD14, Cor. 11.61, scale optimization]

**Proof sketch.** For a positive budget choose its fourth root as scale, making
both the horizontal shift and vertical error equal to four times that root.
For zero budget use every positive shift and take the infimum. -/
theorem levyDistance_le_quarter_of_cdf_comparison (σ ρ : Measure ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hshift : ∀ η : ℝ, 0 < η → ∀ u : ℝ,
      (σ (Set.Iic u)).toReal ≤ (ρ (Set.Iic (u + 4 * η))).toReal + 4 * B / η ^ 3 ∧
      (ρ (Set.Iic u)).toReal ≤ (σ (Set.Iic (u + 4 * η))).toReal + 4 * B / η ^ 3) :
    levyDistance σ ρ ≤ 4 * B ^ (1 / 4 : ℝ) :=
  (by
  have hle (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 < η)
      (he : 4 * η = ε) (herror : 4 * B / η ^ 3 ≤ ε) : levyDistance σ ρ ≤ ε := by
    change sInf {δ : ℝ | 0 ≤ δ ∧ ∀ u : ℝ,
      (ρ (Set.Iic (u - δ))).toReal - δ ≤ (σ (Set.Iic u)).toReal ∧
      (σ (Set.Iic u)).toReal ≤ (ρ (Set.Iic (u + δ))).toReal + δ} ≤ ε
    apply csInf_le ⟨0, fun δ hδ => hδ.1⟩
    refine ⟨hε, ?_⟩
    intro u
    have hr := (hshift η hη u).1
    have hl := (hshift η hη (u - 4 * η)).2
    rw [sub_add_cancel] at hl
    rw [he] at hr hl
    constructor <;> linarith
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · simp only [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), mul_zero]
    apply le_of_forall_pos_le_add
    intro ε hε
    simpa only [zero_add] using
      hle ε (ε / 4) hε.le (by positivity) (by ring) (by simp; exact hε.le)
  · let η := B ^ (1 / 4 : ℝ)
    have hη : 0 < η := Real.rpow_pos_of_pos hBpos _
    have he : η ^ 4 = B := by
      change (B ^ (1 / 4 : ℝ)) ^ 4 = B
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB]
      norm_num
    apply hle (4 * η) η (by positivity) hη rfl
    rw [← he]
    field_simp
    norm_num
)

/-- The Lévy distance of matching-moment sums has fourth-root error in their
third-moment budget. [OD14, Cor. 11.61]

**Proof sketch.** Sandwich a half-line indicator between translated smooth
cutoffs, whose third derivatives are of order the inverse cube of the width.
Choose the fourth root of the moment budget as width and take the CDF infimum. -/
theorem sum_invariance_levy :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} {Ω Ξ : Type*}
      [MeasurableSpace Ω] [MeasurableSpace Ξ]
      (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (X : Fin n → Ω → ℝ) (Y : Fin n → Ξ → ℝ), MatchesSumMoments X Y μ ν →
        levyDistance (μ.map fun ω => ∑ i, X i ω) (ν.map fun ω => ∑ i, Y i ω) ≤
          K * (thirdMomentSum X μ + thirdMomentSum Y ν) ^ (1 / 4 : ℝ) := (by
  refine ⟨4, by norm_num, ?_⟩
  intro n Ω Ξ _ _ μ ν _ _ X Y hXY
  have hU := (memLp_finset_sum Finset.univ (fun i _ => hXY.memLp_left i)).aemeasurable
  have hV := (memLp_finset_sum Finset.univ (fun i _ => hXY.memLp_right i)).aemeasurable
  let σ := μ.map (fun ω => ∑ i, X i ω)
  let ρ := ν.map (fun ω => ∑ i, Y i ω)
  let B := thirdMomentSum X μ + thirdMomentSum Y ν
  have hB : 0 ≤ B := add_nonneg (thirdMomentSum_nonneg X μ) (thirdMomentSum_nonneg Y ν)
  letI : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map hU
  letI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hV
  have herror (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (C : ℝ) (hC : 0 ≤ C)
      (hderiv : ∀ t, |iteratedDeriv 3 φ t| ≤ C) :
      |(∫ x, φ x ∂σ) - (∫ x, φ x ∂ρ)| ≤ C * B := by
    rw [integral_map hU hφ.continuous.aestronglyMeasurable,
      integral_map hV hφ.continuous.aestronglyMeasurable]
    exact (sum_invariance X Y hXY φ hφ C hC hderiv).trans
      (mul_le_mul_of_nonneg_right (by linarith) hB)
  apply levyDistance_le_quarter_of_cdf_comparison σ ρ B hB
  intro η hη u
  constructor
  · exact Invariance.cdf_le_shift_of_smooth_comparison σ ρ B herror η hη u
  · apply Invariance.cdf_le_shift_of_smooth_comparison ρ σ B _ η hη u
    intro φ hφ C hC hderiv
    simpa only [abs_sub_comm] using herror φ hφ C hC hderiv
)

/-- A centered variance-one sum satisfies a fourth-root Kolmogorov estimate.
[OD14, Cor. 11.62] Here this follows from the sharper classical linear-error
result already formalized in `ThresholdFunctions.Gaussian.BerryEsseen`.

**Proof sketch.** Apply the classical estimate using measurable representatives
of the inputs. For a budget at most one, its fourth root dominates the budget.
For a larger budget, use the universal bound of one on Kolmogorov distance. -/
theorem berryEsseen_quarter_power :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin n → Ω → ℝ),
      iIndepFun X μ → (∀ i, MemLp (X i) 3 μ) →
      (∀ i, (∫ ω, X i ω ∂μ) = 0) → (∑ i, ∫ ω, X i ω ^ 2 ∂μ) = 1 →
        kolmogorovDistance (μ.map fun ω => ∑ i, X i ω) standardGaussianMeasure ≤
          K * thirdMomentSum X μ ^ (1 / 4 : ℝ) := (by
  let C : ℝ := 140 + 2 * (2 + (standardGaussianPDF 0)⁻¹)
  have hC : 0 < C := by
    have hp := inv_pos.mpr (standardGaussianPDF_pos 0)
    dsimp [C]
    linarith
  refine ⟨C + 1, by linarith, ?_⟩
  intro n Ω _ μ _ X hInd hX hMean hsecond
  let B := thirdMomentSum X μ
  have hB : 0 ≤ B := thirdMomentSum_nonneg X μ
  have hroot : 0 ≤ B ^ (1 / 4 : ℝ) := Real.rpow_nonneg hB _
  have hlinear :
      kolmogorovDistance (μ.map fun ω => ∑ i, X i ω) standardGaussianMeasure ≤ C * B :=
    Invariance.kolmogorovDistance_sum_le_of_memLp μ X hInd hX hMean hsecond
  by_cases hsmall : B ≤ 1
  · calc
      _ ≤ C * B := hlinear
      _ ≤ C * B ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one hB hsmall (by norm_num)) hC.le
      _ ≤ (C + 1) * B ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hroot
  · letI : IsProbabilityMeasure standardGaussianMeasure := by
      rw [standardGaussianMeasure_eq]
      infer_instance
    letI : IsProbabilityMeasure (μ.map fun ω => ∑ i, X i ω) :=
      Measure.isProbabilityMeasure_map
        (memLp_finset_sum Finset.univ (fun i _ => hX i)).aemeasurable
    calc
      _ ≤ 1 := kolmogorovDistance_le_one _ _
      _ ≤ B ^ (1 / 4 : ℝ) := Real.one_le_rpow (le_of_not_ge hsmall) (by norm_num)
      _ ≤ (C + 1) * B ^ (1 / 4 : ℝ) := by nlinarith [mul_nonneg hC.le hroot]
)

end BooleanAnalysis.GaussianSpace
