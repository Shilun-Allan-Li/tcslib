/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.GaussianSpace.Invariance.Smoothing
import TCSlib.BooleanAnalysis.GaussianSpace.SumInvariance.Smoothing

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Lipschitz tests from third-order comparison

## Main definitions

The existing smooth approximations and finite third moments are reused.

## Main results

* `exists_lipschitz_expectation_bound_of_third_derivative`: a third-order smooth
  comparison implies a cube-root Lipschitz comparison, uniformly over probability spaces.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.5, Corollary 11.59.
-/

open MeasureTheory
open scoped NNReal

namespace BooleanAnalysis.GaussianSpace.Invariance

/-- An error bound at every positive scale gives the optimized cube-root bound.
[OD14, Cor. 11.59, scalar optimization]

**Proof sketch.** For a positive budget choose its cube root as scale. For zero
budget let the positive scale tend to zero, using an arbitrary positive error. -/
private theorem le_mul_cuberoot_of_forall_scale {a c B A D : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hscale : ∀ η : ℝ, 0 < η → a ≤ A * c * η + D * c * B / η ^ 2) :
    a ≤ (A + D) * c * B ^ (1 / 3 : ℝ) := by
  rcases eq_or_lt_of_le hB with rfl | hB
  · simp only [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), mul_zero]
    apply le_of_forall_pos_le_add
    intro ε hε
    have hden : 0 < A * c + 1 := by positivity
    have h := hscale (ε / (A * c + 1)) (div_pos hε hden)
    simp only [mul_zero, zero_div, add_zero, zero_add] at h ⊢
    refine h.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  · let η := B ^ (1 / 3 : ℝ)
    have hη : 0 < η := Real.rpow_pos_of_pos hB _
    have he : η ^ 3 = B := by
      change (B ^ (1 / 3 : ℝ)) ^ 3 = B
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le]
      norm_num
    calc
      a ≤ A * c * η + D * c * B / η ^ 2 := hscale η hη
      _ = (A + D) * c * B ^ (1 / 3 : ℝ) := by
        change _ = (A + D) * c * η
        rw [← he]
        field_simp

/-- Uniform approximation of a test transfers a smooth comparison with two
expectation errors, one for each probability space.

**Proof sketch.** Finite third moments make the smooth tests integrable. Bound
each approximation error by its uniform bound, and add the three differences
using the triangle inequality. -/
private theorem expectation_comparison_of_uniform_approximation
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {U : Ω → ℝ} {V : Ξ → ℝ} (hU : MemLp U 3 μ) (hV : MemLp V 3 ν)
    (B : ℝ)
    (herror : ∀ (φ : ℝ → ℝ), ContDiff ℝ 3 φ →
      ∀ C : ℝ, 0 ≤ C → (∀ t, |iteratedDeriv 3 φ t| ≤ C) →
        |(∫ ω, φ (U ω) ∂μ) - (∫ ω, φ (V ω) ∂ν)| ≤ C * B)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀ t, |iteratedDeriv 3 φ t| ≤ C)
    (D : ℝ) (happ : ∀ t, |ψ t - φ t| ≤ D) :
    |(∫ ω, ψ (U ω) ∂μ) - (∫ ω, ψ (V ω) ∂ν)| ≤ 2 * D + C * B := by
  have hleft := abs_integral_sub_le_uniform
    (integrable_test_of_memLp 2 hU φ hφ C hderiv)
    (hψ.comp_aestronglyMeasurable hU.aestronglyMeasurable)
    (fun ω => by simpa only [abs_sub_comm] using happ (U ω))
  have hright := abs_integral_sub_le_uniform
    (integrable_test_of_memLp 2 hV φ hφ C hderiv)
    (hψ.comp_aestronglyMeasurable hV.aestronglyMeasurable)
    (fun ω => by simpa only [abs_sub_comm] using happ (V ω))
  calc
    _ ≤ |(∫ ω, ψ (U ω) ∂μ) - ∫ ω, φ (U ω) ∂μ| +
        (|(∫ ω, φ (U ω) ∂μ) - ∫ ω, φ (V ω) ∂ν| +
          |(∫ ω, φ (V ω) ∂ν) - ∫ ω, ψ (V ω) ∂ν|) :=
      (abs_sub_le _ _ _).trans (add_le_add_left (abs_sub_le _ _ _) _)
    _ ≤ D + (C * B + D) :=
      add_le_add (by simpa only [abs_sub_comm] using hleft)
        (add_le_add (herror φ hφ C hC hderiv) hright)
    _ = _ := by ring

/-- A third-derivative comparison with budget `B` gives a universal cube-root
comparison for every Lipschitz test. [OD14, Cor. 11.59]

**Proof sketch.** Smooth at width `η`. Uniform approximation contributes `2cη`,
and the third derivative contributes a multiple of `cB/η²`. Optimize the scale,
including the zero-budget case by arbitrarily small positive widths. -/
theorem exists_lipschitz_expectation_bound_of_third_derivative :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω Ξ : Type*}
      [MeasurableSpace Ω] [MeasurableSpace Ξ]
      (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      {U : Ω → ℝ} {V : Ξ → ℝ}, MemLp U 3 μ → MemLp V 3 ν →
      ∀ (B : ℝ), 0 ≤ B →
      (∀ (φ : ℝ → ℝ), ContDiff ℝ 3 φ →
        ∀ C : ℝ, 0 ≤ C → (∀ t, |iteratedDeriv 3 φ t| ≤ C) →
          |(∫ ω, φ (U ω) ∂μ) - (∫ ω, φ (V ω) ∂ν)| ≤ C * B) →
      ∀ (c : ℝ≥0) (ψ : ℝ → ℝ), LipschitzWith c ψ →
        |(∫ ω, ψ (U ω) ∂μ) - (∫ ω, ψ (V ω) ∂ν)| ≤
          K * (c : ℝ) * B ^ (1 / 3 : ℝ) :=
  (by
  obtain ⟨A, hA, hsmooth⟩ := exists_smooth_lipschitz_approximation
  refine ⟨2 + A 3, by linarith [hA 3], ?_⟩
  intro Ω Ξ _ _ μ ν _ _ U V hU hV B hB herror c ψ hψ
  apply le_mul_cuberoot_of_forall_scale (D := A 3) c.property hB (by norm_num : (0 : ℝ) ≤ 2)
  intro η hη
  obtain ⟨φ, hφ, happ, hD⟩ := hsmooth c ψ hψ η hη
  have hD3 : ∀ t, |iteratedDeriv 3 φ t| ≤ A 3 * (c : ℝ) / η ^ 2 := by
    simpa only [Nat.reduceSub] using hD 3 (by omega)
  have hA3 : 0 < A 3 := hA 3
  have h := expectation_comparison_of_uniform_approximation hU hV B herror ψ hψ.continuous
    φ (hφ.of_le (by norm_cast)) (A 3 * (c : ℝ) / η ^ 2) (by positivity) hD3
    ((c : ℝ) * η) happ
  simpa only [mul_assoc, div_mul_eq_mul_div] using h
)

end BooleanAnalysis.GaussianSpace.Invariance
