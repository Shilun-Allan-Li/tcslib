/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.GaussianSpace.Invariance.Cutoff

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Distribution comparison from third-order tests

## Main definitions

The existing smooth half-line cutoffs and real-valued probabilities are reused.

## Main results

* `cdf_le_shift_of_smooth_comparison`: smooth comparison bounds a CDF by a shifted CDF.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.5, Corollary 11.61.
-/

open MeasureTheory

namespace BooleanAnalysis.GaussianSpace.Invariance

/-- A cutoff between two half-lines has expectation between their probabilities.

**Proof sketch.** The cutoff lies between the indicators of the two half-lines.
Its boundedness gives integrability. Integrate the pointwise inequalities and
evaluate the indicator integrals as half-line probabilities. -/
private lemma integral_cutoff_sandwich (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (φ : ℝ → ℝ) (hφ : Continuous φ) (u v : ℝ)
    (hrange : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hleft : ∀ x, x ≤ u → φ x = 1)
    (hright : ∀ x, v ≤ x → φ x = 0) :
    (μ (Set.Iic u)).toReal ≤ (∫ x, φ x ∂μ) ∧
      (∫ x, φ x ∂μ) ≤ (μ (Set.Iic v)).toReal := by
  have hi : Integrable φ μ := by
    refine (integrable_const (1 : ℝ)).mono' hφ.aestronglyMeasurable ?_
    filter_upwards [] with x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hrange x).1] using (hrange x).2
  have hind (w : ℝ) : Integrable ((Set.Iic w).indicator (fun _ : ℝ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator measurableSet_Iic
  constructor
  · have h := integral_mono (hind u) hi (fun x => by
      by_cases hx : x ∈ Set.Iic u
      · rw [Set.indicator_of_mem hx, hleft x hx]
      · rw [Set.indicator_of_notMem hx]
        exact (hrange x).1)
    simpa only [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one] using h
  · have h := integral_mono hi (hind v) (fun x => by
      by_cases hx : x ∈ Set.Iic v
      · rw [Set.indicator_of_mem hx]
        exact (hrange x).2
      · rw [Set.indicator_of_notMem hx, hright x (le_of_not_ge hx)])
    simpa only [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one] using h

/-- A third-derivative comparison bounds one distribution function by a translated
one, with transition width `4η` and error `4B/η³`. [OD14, Cor. 11.61]

**Proof sketch.** Sandwich a smooth cutoff expectation between the two endpoint
half-line probabilities. Its third derivative is at most `4/η³`, so the assumed
smooth comparison controls the difference between its two expectations. -/
theorem cdf_le_shift_of_smooth_comparison (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (B : ℝ)
    (herror : ∀ (φ : ℝ → ℝ), ContDiff ℝ 3 φ →
      ∀ C : ℝ, 0 ≤ C → (∀ t, |iteratedDeriv 3 φ t| ≤ C) →
        |(∫ x, φ x ∂μ) - (∫ x, φ x ∂ν)| ≤ C * B)
    (η : ℝ) (hη : 0 < η) (u : ℝ) :
    (μ (Set.Iic u)).toReal ≤
      (ν (Set.Iic (u + 4 * η))).toReal + 4 * B / η ^ 3 :=
  (by
  obtain ⟨φ, hφ, hrange, hleft, hright, hD⟩ := exists_contDiff_cutoff 2 u hη
  norm_num at hφ hright hD
  have hμ := integral_cutoff_sandwich μ φ hφ.continuous u (u + 4 * η) hrange hleft hright
  have hν := integral_cutoff_sandwich ν φ hφ.continuous u (u + 4 * η) hrange hleft hright
  have he := herror φ hφ (4 / η ^ 3) (by positivity) hD
  calc
    _ ≤ ∫ x, φ x ∂μ := hμ.1
    _ ≤ (∫ x, φ x ∂ν) + (4 / η ^ 3) * B := by
      linarith [le_abs_self ((∫ x, φ x ∂μ) - (∫ x, φ x ∂ν))]
    _ ≤ (ν (Set.Iic (u + 4 * η))).toReal + (4 / η ^ 3) * B :=
      add_le_add_right hν.2 _
    _ = _ := by ring
)

end BooleanAnalysis.GaussianSpace.Invariance
