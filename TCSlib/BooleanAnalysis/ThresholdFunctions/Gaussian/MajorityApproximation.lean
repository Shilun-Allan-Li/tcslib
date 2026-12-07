/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.SharpRegularStability
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MajorityRepresentation

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Quantitative Gaussian approximation of majority stability

## Main definitions

Odd-arity majority and its normalized homogeneous representation are reused.

## Main results

Majority stability converges to the Gaussian arcsine value with error at most
`C / (sqrt (1-ρ²) * sqrt (2k+1))`, for a universal constant `C`.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §5.2, Theorem 5.18.
-/

open scoped BigOperators
open Filter

namespace BooleanAnalysis.ThresholdFunctions

/-- Majority stability has the Gaussian limit and an inverse-square-root
arity error, without using its exact Fourier coefficients. [OD14, Thm. 5.18]

**Proof sketch.** The normalized equal-coefficient representation is regular
with coefficient bound `1/sqrt(2k+1)`. Apply the variance-sensitive threshold
estimate. Its error tends to zero because the odd arity tends to infinity. -/
theorem majority_gaussian_approximation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ : ℝ}, |ρ| < 1 →
      Tendsto (fun k : ℕ ↦ noiseStability ρ (majority k)) atTop
        (nhds ((2 / Real.pi) * Real.arcsin ρ)) ∧
      ∀ k : ℕ, |noiseStability ρ (majority k) - (2 / Real.pi) * Real.arcsin ρ| ≤
        C / (Real.sqrt (1 - ρ ^ 2) * Real.sqrt (2 * (k : ℝ) + 1)) := by
  obtain ⟨C, hC, hsharp⟩ := regular_ltf_stability_sharp
  refine ⟨C, hC, fun {ρ} hρ ↦ ?_⟩
  have hbound (k : ℕ) :
      |noiseStability ρ (majority k) - (2 / Real.pi) * Real.arcsin ρ| ≤
        C / (Real.sqrt (1 - ρ ^ 2) * Real.sqrt (2 * (k : ℝ) + 1)) := by
    have h := hsharp (fun _ : Fin (2 * k + 1) ↦ 1 / Real.sqrt (2 * (k : ℝ) + 1))
      (majority_homogeneous_normalized k) (majority_normalized_coefficient_sq_sum k)
      (fun _ ↦ (majority_normalized_coefficient_abs k).le) hρ
    convert h using 1
    ring
  refine ⟨?_, hbound⟩
  have hdim : Tendsto (fun k : ℕ ↦ 2 * (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
      tendsto_natCast_atTop_atTop
  have hroot : Tendsto (fun k : ℕ ↦ 1 / Real.sqrt (2 * (k : ℝ) + 1)) atTop (nhds 0) := by
    simpa only [Function.comp_apply, Real.sqrt_inv, Real.sqrt_zero, one_div] using
      (tendsto_inv_atTop_zero.comp hdim).sqrt
  have herr : Tendsto (fun k : ℕ ↦
      C / (Real.sqrt (1 - ρ ^ 2) * Real.sqrt (2 * (k : ℝ) + 1))) atTop (nhds 0) := by
    convert hroot.const_mul (C / Real.sqrt (1 - ρ ^ 2)) using 1
    · funext k
      ring
    · rw [mul_zero]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using squeeze_zero (fun k ↦ abs_nonneg _) hbound herr

end BooleanAnalysis.ThresholdFunctions
