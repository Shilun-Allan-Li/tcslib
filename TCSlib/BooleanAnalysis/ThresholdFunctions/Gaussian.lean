/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import TCSlib.BooleanAnalysis.ThresholdFunctions.Affine
import TCSlib.BooleanAnalysis.GaussianSpace.MajorityIsStablest
import TCSlib.BooleanAnalysis.ThresholdFunctions.GaussianBasics
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.Stein
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.Concentration
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.IndependentSums
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.SteinRemainder
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.RandomWindows
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.BerryEsseen
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.SteinPairing
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.AbsoluteStein
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.AbsoluteExpectation
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.Rademacher
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.Angles
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.AngularMoments
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.RademacherCDF
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MaskedRademacher
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MaskMoments
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.ThresholdComparison
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.GaussianWindows
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MaskedComparison
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.ThresholdMaskStability
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.SmallNoise
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.UniformMaskComparison
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.RegularStability
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.AnchoredMoments
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.AnchoredMaskComparison
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.SharpRegularStability
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MajorityRepresentation
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MajorityApproximation
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.FourierProjection
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MajorityMonotonicity
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MajorityFourierRecurrence
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MajorityWeightMonotonicity
import TCSlib.BooleanAnalysis.ThresholdFunctions.Majority
import TCSlib.BooleanAnalysis.ThresholdFunctions.GaussianTail

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Gaussian tools and regular threshold functions

This file states the Gaussian and central-limit results used in Chapter 5, together with their
applications to regular linear threshold functions and majority.

## Contents

* `Gaussian.Stein`: half-line Stein solutions, slope bounds, and integral increments.
* `Gaussian.Concentration`: interval ramps and third-moment bounds for truncated squares.
* `Gaussian.IndependentSums`: concentration of normalized and leave-one-out sums.
* `Gaussian.SteinRemainder`: slope increments and Taylor remainder bounds.
* `Gaussian.RandomWindows`: weighted random-interval estimates from independence.
* `Gaussian.BerryEsseen`: leave-one-out Stein estimates and the quantitative central limit bound.
* `Gaussian.SteinPairing`: shared independent-sum Stein residual decomposition.
* `Gaussian.AbsoluteStein`: the absolute-value Stein equation and slope bounds.
* `Gaussian.AbsoluteExpectation`: third-moment bounds on expected absolute sums.
* `Gaussian.Rademacher`: normalized weighted-sign sums and their Gaussian approximation.
* `Gaussian.Angles`: endpoint square-root continuity of Gaussian angular probabilities.
* `Gaussian.AngularMoments`: second-moment bounds for angular mixtures.
* `Gaussian.RademacherCDF`: scaled distribution-function estimates for weighted signs.
* `Gaussian.MaskedRademacher`: coordinate-flip masks and independent partial sums.
* `Gaussian.MaskMoments`: moments of the mask-induced correlation.
* `Gaussian.ThresholdComparison`: distribution-function comparison for absolute windows.
* `Gaussian.GaussianWindows`: Gaussian absolute-comparison probabilities.
* `Gaussian.MaskedComparison`: Gaussian comparison for each fixed mask.
* `Gaussian.ThresholdMaskStability`: threshold stability as a mask mixture.
* `Gaussian.SmallNoise`: anti-concentration when one partial variance is small.
* `Gaussian.UniformMaskComparison`: uniform approximation over all flip masks.
* `Gaussian.RegularStability`: Gaussian stability of regular homogeneous thresholds.
* `Gaussian.AnchoredMoments`: averaging conditional errors at a reference variance share.
* `Gaussian.AnchoredMaskComparison`: conditional comparison at a reference variance share.
* `Gaussian.SharpRegularStability`: variance-sensitive linear regularity bounds.
* `Gaussian.MajorityRepresentation`: normalized homogeneous representation of majority.
* `Gaussian.MajorityApproximation`: quantitative Gaussian convergence of majority.
* `Gaussian.FourierProjection`: Fourier projection and cube Laplacian identities.
* `Gaussian.MajorityMonotonicity`: adding two coordinates to majority.
* `Gaussian.MajorityFourierRecurrence`: majority coefficient recurrence and symmetry.
* `Gaussian.MajorityWeightMonotonicity`: decreasing majority level prefixes and stability.

## Main definitions

* `standardGaussianCDF`, `standardGaussianTail`, and `gaussianIsoperimetric`.
* `kolmogorovDistance` for one-dimensional probability measures.
* `gaussianQuadrantProbability` for a correlated standard Gaussian pair.

## Main results

* `berryEsseen`: the quantitative central limit theorem used in the chapter.
* `rademacher_abs_expectation`: Theorem 5.16 for regular Rademacher sums.
* `sheppard_formula`: the quadrant probability of correlated Gaussians.
* `regular_ltf_stability` and `majority_stability_limit`.
* `majority_is_stablest`: the epsilon-delta form of Majority Is Stablest.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014;
  arXiv edition, 2021, Chapter 5.
* [Ber41] A. C. Berry, The accuracy of the Gaussian approximation to the sum of independent
  variates, 1941.
* [Ess42] C.-G. Esseen, On the Liapunoff limit of error in the theory of probability, 1942.
* [She99] W. F. Sheppard, On the application of the theory of error to cases of normal
  distribution and normal correlation, 1899.
* [KKMO07] S. Khot, G. Kindler, E. Mossel, and R. O'Donnell, Optimal inapproximability results for
  MAX-CUT and other 2-variable CSPs?, 2007.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace BooleanAnalysis
namespace ThresholdFunctions

variable {n : ℕ}

/-! ## Quantitative central limit statements -/

/-- The Berry-Esseen theorem bounds the Kolmogorov distance from a normalized sum of independent,
mean-zero variables to the standard Gaussian by a universal constant times the sum of third
absolute moments. [OD14, §5.2, Berry-Esseen Theorem; Ber41; Ess42]

**Proof sketch.** Apply the independent-sum Stein estimate. A truncated-square
concentration bound controls the discontinuity of the half-line indicator;
leave-one-out Taylor remainders are bounded by the third absolute moments. -/
theorem berryEsseen :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
        [IsProbabilityMeasure μ] (X : Fin n → Ω → ℝ),
      iIndepFun X μ → (∀ i, Measurable (X i)) →
      (∀ i, Integrable (fun ω ↦ |X i ω| ^ 3) μ) →
      (∀ i, ∫ ω, X i ω ∂μ = 0) →
      (∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂μ = 1) →
      kolmogorovDistance (μ.map fun ω ↦ ∑ i : Fin n, X i ω) standardGaussianMeasure ≤
        c * ∑ i : Fin n, ∫ ω, |X i ω| ^ 3 ∂μ := by
  refine ⟨140 + 2 * (2 + (standardGaussianPDF 0)⁻¹), ?_, ?_⟩
  · have hp := inv_nonneg.mpr (standardGaussianPDF_pos 0).le
    positivity
  · intro n Ω _ μ _ X hInd hX hX3 hMean hsecond
    exact kolmogorovDistance_sum_le μ X hInd hX hX3 hMean hsecond

/-- A normalized Rademacher sum with all coefficients at most `ε` in magnitude has expected
absolute value within `Cε` of `sqrt (2/π)`, for a universal constant `C`.
[OD14, Thm. 5.16]

**Proof sketch.** Apply the absolute-value Stein estimate to independent weighted
Boolean signs. The sum of third absolute moments is at most `ε` times the sum
of squares, which is one. The Gaussian absolute mean is `sqrt (2/π)`. -/
theorem rademacher_abs_expectation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (a : Fin n → ℝ) {ε : ℝ},
      (∑ i : Fin n, a i ^ 2 = 1) → (∀ i, |a i| ≤ ε) →
      |expect (fun x ↦ |∑ i : Fin n, a i * boolToSign (x i)|) -
          Real.sqrt (2 / Real.pi)| ≤ C * ε := by
  exact rademacher_abs_expectation_bound

/-! ## Correlated Gaussians and noise stability -/

/-- A regular unbiased LTF has noise stability close to the Gaussian value
`(2/π) * arcsin ρ`. The displayed denominator makes the chapter's `ρ`-dependence explicit.
[OD14, Thm. 5.17]

**Proof sketch.** Condition on a coordinate-flip mask. Compare the independent
retained and flipped sums to Gaussians using one-dimensional Berry--Esseen and
anti-concentration. Sheppard's formula gives each conditional angular profile;
the mask's second moment controls their average error. -/
theorem regular_ltf_stability :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {n : ℕ} {f : BooleanFunc n} (a : Fin n → ℝ) {ε ρ : ℝ},
      IsHomogeneousLinearThresholdRepresentation f a →
      (∑ i : Fin n, a i ^ 2 = 1) → (∀ i, |a i| ≤ ε) → |ρ| < 1 →
      |noiseStability ρ f - (2 / Real.pi) * Real.arcsin ρ| ≤
        C * Real.sqrt ε / (1 - ρ) := by
  obtain ⟨C, hC, hbound⟩ := regular_ltf_stability_uniform
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro n f a ε ρ hf hnorm hregular hρ
  apply (hbound a hf hnorm hregular hρ).trans
  apply (le_div_iff₀ (sub_pos.mpr (abs_lt.mp hρ).2)).mpr
  have hm := mul_le_mul_of_nonneg_left
    (show 1 - ρ ≤ 2 by linarith [(abs_lt.mp hρ).1])
    (mul_nonneg hC (Real.sqrt_nonneg ε))
  nlinarith

/-- For nonnegative correlation, majority's stability decreases with odd input length and converges
to `(2/π) * arcsin ρ`, with the stated square-root error scale. [OD14, Thm. 5.18]

**Proof sketch.** Compare Fourier level weights to obtain monotonicity in the
dimension. The normalized homogeneous representation and the variance-sensitive
Gaussian approximation give the limit and its quantitative error. Monotonicity
then places every term above its limit. -/
theorem majority_stability_limit :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ : ℝ}, ρ ∈ Set.Ico (0 : ℝ) 1 →
      (∀ k : ℕ, noiseStability ρ (majority (k + 1)) ≤ noiseStability ρ (majority k)) ∧
      Filter.Tendsto (fun k : ℕ ↦ noiseStability ρ (majority k)) Filter.atTop
        (nhds ((2 / Real.pi) * Real.arcsin ρ)) ∧
      ∀ k : ℕ,
        (2 / Real.pi) * Real.arcsin ρ ≤ noiseStability ρ (majority k) ∧
          noiseStability ρ (majority k) ≤ (2 / Real.pi) * Real.arcsin ρ +
            C / (Real.sqrt (1 - ρ ^ 2) * Real.sqrt (2 * k + 1)) := by
  -- The normalized majority representation gives both convergence and its quantitative rate
  -- directly from the variance-sensitive regular threshold estimate.
  have key : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ : ℝ}, ρ ∈ Set.Ico (0 : ℝ) 1 →
      Filter.Tendsto (fun k : ℕ ↦ noiseStability ρ (majority k)) Filter.atTop
          (nhds ((2 / Real.pi) * Real.arcsin ρ)) ∧
        ∀ k : ℕ, noiseStability ρ (majority k) ≤ (2 / Real.pi) * Real.arcsin ρ +
          C / (Real.sqrt (1 - ρ ^ 2) * Real.sqrt (2 * k + 1)) := by
    obtain ⟨C, hC, happrox⟩ := majority_gaussian_approximation
    refine ⟨C, hC, fun {ρ} hρ ↦ ?_⟩
    obtain ⟨htend, hbound⟩ := happrox (abs_lt.mpr ⟨by linarith [hρ.1], hρ.2⟩)
    refine ⟨htend, fun k ↦ ?_⟩
    have h := (abs_le.mp (hbound k)).2
    linarith
  obtain ⟨C, hC0, hkey⟩ := key
  refine ⟨C, hC0, fun {ρ} hρ ↦ ?_⟩
  obtain ⟨htend, hupper⟩ := hkey hρ
  have hanti : ∀ k : ℕ, noiseStability ρ (majority (k + 1)) ≤ noiseStability ρ (majority k) :=
    fun k ↦ majority_noiseStability_antitone_direct hρ.1 (le_of_lt hρ.2) k
  refine ⟨hanti, htend, fun k ↦ ⟨?_, hupper k⟩⟩
  -- the stability sequence decreases to its limit, so every term is at least the limit
  exact (antitone_nat_of_succ_le hanti).le_of_tendsto htend k

/-- The logarithmic error in quantitative Majority Is Stablest can be made
arbitrarily small by a positive influence threshold. -/
private lemma exists_small_log_error (C ρ ε : ℝ) (hρ : ρ < 1) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ Real.exp (-2) ∧
      4 * C * Real.log (Real.log (1 / τ)) /
        ((1 - ρ) * Real.log (1 / τ)) ≤ ε := by
  have ht : Filter.Tendsto
      (fun t : ℝ ↦ 4 * C * Real.log t / ((1 - ρ) * t))
      Filter.atTop (nhds 0) := by
    simpa only [pow_one, add_zero, mul_zero, mul_div_assoc] using
      (Real.tendsto_pow_log_div_mul_add_atTop (1 - ρ) 0 1
        (by linarith)).const_mul (4 * C)
  obtain ⟨t, ht2, hterr⟩ := ((Filter.eventually_ge_atTop (2 : ℝ)).and
    (ht.eventually_lt_const hε)).exists
  refine ⟨Real.exp (-t), Real.exp_pos _,
    Real.exp_le_exp.mpr (by linarith), ?_⟩
  exact le_of_lt (by
    simpa only [one_div, Real.log_inv, Real.log_exp, neg_neg] using hterr)

/-- Among unbiased bounded functions whose individual influences are sufficiently small, majority
asymptotically maximizes noise stability. This is an epsilon-delta rendering of the chapter's
`o_τ(1)` term. [OD14, §5.2, Majority Is Stablest; KKMO07]

**Proof sketch.** Rescale the function to the unit interval and apply the quantitative
general-volume Majority Is Stablest theorem from GaussianSpace. Its logarithmic error tends
to zero with the influence threshold. The affine stability formula and Sheppard's formula
convert the half-volume bound back to the balanced sign convention. -/
theorem majority_is_stablest {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧ ∀ {n : ℕ} (f : BooleanFunc n),
      (∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) → expect f = 0 → maxInfluence f ≤ τ →
        noiseStability ρ f ≤ (2 / Real.pi) * Real.arcsin ρ + ε := by
  obtain ⟨C, _, hbound⟩ := GaussianSpace.majority_is_stablest_general_volume
  intro ε hε
  obtain ⟨τ, hτ, hτsmall, herror⟩ := exists_small_log_error C ρ ε hρ.2 hε
  refine ⟨τ, hτ, ?_⟩
  intro n f hf hmean hmax
  let g : BooleanFunc n := fun x ↦ (1 / 2 : ℝ) * f x + 1 / 2
  have hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    obtain ⟨hlo, hhi⟩ := hf x
    constructor <;> dsimp [g] <;> linarith
  have hgmean : expect g = 1 / 2 := by
    rw [show g = (fun x ↦ (1 / 2 : ℝ) * f x + 1 / 2) from rfl,
      expect_add, expect_const_mul, hmean, expect_const]
    ring
  have hlog : 2 ≤ Real.log (1 / τ) := by
    have h := (Real.log_le_iff_le_exp hτ).2 hτsmall
    simpa only [one_div, Real.log_inv] using
      (show 2 ≤ -Real.log τ by linarith)
  have hinf (i : Fin n) :
      KKL.noisyInfluence (1 - 1 / Real.log (1 / τ)) i g ≤ τ := by
    calc
      _ ≤ influence i g := KKL.noisyInfluence_le_influence i g _
        (sub_nonneg.mpr ((div_le_one (by linarith)).2 (by linarith)))
        (sub_le_self _ (one_div_nonneg.mpr (by linarith)))
      _ = (1 / 2 : ℝ) ^ 2 * influence i f := influence_affine _ _ _ _
      _ ≤ influence i f := by nlinarith [influence_nonneg i f]
      _ ≤ |influence i f| := le_abs_self _
      _ ≤ maxInfluence f :=
        le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)
      _ ≤ τ := hmax
  have hs := hbound g hg τ hτ hτsmall hinf ρ hρ
  rw [hgmean, GaussianSpace.gaussianHalfspaceStability_half,
    sheppard_formula ⟨by linarith [hρ.1], hρ.2.le⟩,
    show g = (fun x ↦ (1 / 2 : ℝ) * f x + 1 / 2) from rfl,
    noiseStability_affine, hmean] at hs
  have hprofile : 4 * (1 / 2 - Real.arccos ρ / (2 * Real.pi)) - 1 =
      (2 / Real.pi) * Real.arcsin ρ := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    field_simp
    ring
  have herr : 4 * (C * Real.log (Real.log (1 / τ)) /
      ((1 - ρ) * Real.log (1 / τ))) ≤ ε := by
    convert herror using 1; ring
  nlinarith

end ThresholdFunctions
end BooleanAnalysis
