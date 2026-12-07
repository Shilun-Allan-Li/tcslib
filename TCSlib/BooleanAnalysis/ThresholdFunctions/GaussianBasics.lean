/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.GaussianPolar
import TCSlib.BooleanAnalysis.ThresholdFunctions.GaussianTail

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Scalar Gaussian distribution comparisons

## Main definitions

* `kolmogorovDistance`: the uniform distance between distribution functions.
* `gaussianQuadrantProbability`: the lower-left correlated Gaussian quadrant mass.

## Main results

* `sheppard_formula`: the exact quadrant probability in terms of the correlation.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; arXiv edition, 2021, §5.2.
* [She99] W. F. Sheppard, On the application of the theory of error to cases of normal
  distribution and normal correlation, 1899.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace BooleanAnalysis.ThresholdFunctions

/-- The Kolmogorov distance between two real-valued probability measures.

[OD14, §5.2] -/
noncomputable def kolmogorovDistance (μ ν : Measure ℝ) : ℝ :=
  sSup (Set.range fun t : ℝ ↦ |(μ (Set.Iic t)).toReal - (ν (Set.Iic t)).toReal|)

/-- The Kolmogorov distance is the supremum of the absolute differences of
the two measures' cumulative distribution functions. [OD14, §5.2] -/
lemma kolmogorovDistance_eq (μ ν : Measure ℝ) :
    kolmogorovDistance μ ν =
      sSup (Set.range fun t : ℝ ↦
        |(μ (Set.Iic t)).toReal - (ν (Set.Iic t)).toReal|) := (by
  rfl
)

/-- A pointwise bound on differences of cumulative probabilities bounds their
Kolmogorov distance. [OD14, §5.2] -/
lemma kolmogorovDistance_le {μ ν : Measure ℝ} {C : ℝ}
    (h : ∀ t : ℝ, |(μ (Set.Iic t)).toReal - (ν (Set.Iic t)).toReal| ≤ C) :
    kolmogorovDistance μ ν ≤ C := by
  rw [kolmogorovDistance_eq]
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact h t)

/-- Cumulative probabilities of probability measures differ by at most one. -/
private lemma abs_measure_Iic_sub_le_one (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ) :
    |(μ (Set.Iic t)).toReal - (ν (Set.Iic t)).toReal| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [(show 0 ≤ (μ (Set.Iic t)).toReal from ENNReal.toReal_nonneg),
    (show 0 ≤ (ν (Set.Iic t)).toReal from ENNReal.toReal_nonneg),
    (show (μ (Set.Iic t)).toReal ≤ 1 from by
      simpa only [measureReal_univ_eq_one] using
        (measureReal_mono (μ := μ) (Set.subset_univ (Set.Iic t)))),
    (show (ν (Set.Iic t)).toReal ≤ 1 from by
      simpa only [measureReal_univ_eq_one] using
        (measureReal_mono (μ := ν) (Set.subset_univ (Set.Iic t))))]

/-- The Kolmogorov distance of probability measures is at most one.
[OD14, §5.2] -/
lemma kolmogorovDistance_le_one (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    kolmogorovDistance μ ν ≤ 1 :=
  kolmogorovDistance_le (abs_measure_Iic_sub_le_one μ ν)

/-- Each difference of cumulative probabilities is bounded by the Kolmogorov
distance of the two probability measures. [OD14, §5.2] -/
lemma abs_measure_Iic_sub_le_kolmogorovDistance (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ) :
    |(μ (Set.Iic t)).toReal - (ν (Set.Iic t)).toReal| ≤ kolmogorovDistance μ ν := by
  rw [kolmogorovDistance_eq]
  apply le_csSup
  · exact ⟨1, by rintro _ ⟨z, rfl⟩; exact abs_measure_Iic_sub_le_one μ ν z⟩
  · exact ⟨t, rfl⟩

/-- The lower-left quadrant probability for a standard Gaussian pair of correlation `ρ`.
The pair is realized from independent standard Gaussians as
`(z₁, ρ z₁ + sqrt (1-ρ²) z₂)`.

[OD14, §5.2, Sheppard's Formula] -/
noncomputable def gaussianQuadrantProbability (ρ : ℝ) : ℝ :=
  (((standardGaussianMeasure.prod standardGaussianMeasure)
      {z : ℝ × ℝ | z.1 ≤ 0 ∧ ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2 ≤ 0}).toReal)

/-- The correlated Gaussian quadrant mass is the real-valued product-law
probability of its two defining lower half-planes. [OD14, §5.2] -/
lemma gaussianQuadrantProbability_eq (ρ : ℝ) :
    gaussianQuadrantProbability ρ =
      (((standardGaussianMeasure.prod standardGaussianMeasure)
        {z : ℝ × ℝ | z.1 ≤ 0 ∧
          ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2 ≤ 0}).toReal) := rfl

/-- Sheppard's formula evaluates the same-sign quadrant probability of two correlated standard
Gaussians. [OD14, §5.2, Sheppard's Formula; She99]

**Proof sketch.** Express the correlated pair as a linear image of two independent Gaussians.
Rotational invariance makes its direction uniform, and the relevant planar wedge has angle
`π - arccos ρ`; dividing by `2π` gives the quadrant probability. -/
theorem sheppard_formula {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    gaussianQuadrantProbability ρ = 1 / 2 - Real.arccos ρ / (2 * Real.pi) := by
  obtain ⟨hρ1, hρ2⟩ := hρ
  have hpipos := Real.pi_pos
  set α : ℝ := Real.arccos ρ with hα
  have hcos : Real.cos α = ρ := Real.cos_arccos hρ1 hρ2
  have hsin : Real.sin α = Real.sqrt (1 - ρ ^ 2) := by rw [hα, Real.sin_arccos]
  have h0 : 0 ≤ α := Real.arccos_nonneg ρ
  have hpi : α ≤ Real.pi := Real.arccos_le_pi ρ
  set A : Set (ℝ × ℝ) :=
    {z : ℝ × ℝ | z.1 ≤ 0 ∧ ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2 ≤ 0} with hAdef
  have hAmeas : MeasurableSet A := by
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_fst measurable_const
    · exact measurableSet_le
        ((measurable_fst.const_mul ρ).add (measurable_snd.const_mul _)) measurable_const
  have hcone : ∀ r θ : ℝ, 0 < r →
      ((r * Real.cos θ, r * Real.sin θ) ∈ A ↔
        θ ∈ {θ : ℝ | Real.cos θ ≤ 0 ∧ Real.cos (θ - α) ≤ 0}) := by
    intro r θ hr
    have hcs : Real.cos (θ - α) = ρ * Real.cos θ + Real.sqrt (1 - ρ ^ 2) * Real.sin θ := by
      rw [Real.cos_sub, hcos, hsin]; ring
    simp only [hAdef, Set.mem_setOf_eq, hcs]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
  have hmass : (standardGaussianMeasure.prod standardGaussianMeasure) A
      = ENNReal.ofReal ((2 * Real.pi)⁻¹ * (Real.pi - α)) := by
    rw [standardGaussianMeasure_eq, gaussian_prod_apply hAmeas,
      gaussian_cone_lintegral hAmeas (measurableSet_twoHalfplaneAngles α) hcone,
      angular_measure_two_halfplanes h0 hpi,
      ← ENNReal.ofReal_mul (p := (2 * Real.pi)⁻¹) (by positivity)]
  rw [gaussianQuadrantProbability_eq, hmass,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by linarith))]
  field_simp

end BooleanAnalysis.ThresholdFunctions
