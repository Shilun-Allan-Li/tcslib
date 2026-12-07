/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.MeanValue

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Smooth approximation at every derivative order

## Main definitions

Mathlib convolution and normalized smooth bump functions supply the mollifier.

## Main results

* `lipschitzWith_convolution_left`: the signed-kernel Lipschitz estimate.
* `iteratedDeriv_convolution_compact_left`: scalar derivatives of convolution.
* `exists_smooth_lipschitz_approximation`: one C∞ approximation with simultaneous
  scale-dependent bounds at every positive derivative order.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.5, Proposition 11.58.
-/

open MeasureTheory
open scoped Convolution NNReal

namespace BooleanAnalysis.GaussianSpace.Invariance

/-- Every iterated derivative of a compactly supported real function has compact support. -/
lemma compactSupport_iteratedDeriv {K : ℝ → ℝ} (hK : HasCompactSupport K) (m : ℕ) :
    HasCompactSupport (iteratedDeriv m K) := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using hK
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv
/-- Every iterated derivative of a smooth real function is smooth. -/
private lemma contDiff_iteratedDeriv_smooth {K : ℝ → ℝ}
    (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) K) (m : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv m K) := by
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv m hK
/-- Derivatives of a convolution can be taken on its smooth compactly supported factor.
This is the scalar derivative formula underlying [OD14, Prop. 11.58]. -/
lemma iteratedDeriv_convolution_compact_left {K ψ : ℝ → ℝ}
    (hKc : HasCompactSupport K) (hK : ContDiff ℝ (↑(⊤ : ℕ∞)) K)
    (hψ : LocallyIntegrable ψ volume) (m : ℕ) :
    iteratedDeriv m (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) =
      (iteratedDeriv m K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) := by
  induction m with
  | zero => simp only [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    exact ((compactSupport_iteratedDeriv hKc m).hasDerivAt_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ)
      ((contDiff_iteratedDeriv_smooth hK m).of_le (by simp)) hψ x).deriv
/-- Convolving a Lipschitz real function with a continuous compactly supported kernel
multiplies its Lipschitz constant by the integral of the kernel norm.
[OD14, Prop. 11.58, convolution estimate]

**Proof sketch.** Subtract the convolution integrals, apply the Lipschitz estimate
inside the integral, and integrate the absolute kernel. -/
lemma lipschitzWith_convolution_left {g f : ℝ → ℝ} {c : ℝ≥0}
    (hg : Continuous g) (hgc : HasCompactSupport g) (hf : LipschitzWith c f) :
    LipschitzWith (c * ⟨∫ t, ‖g t‖, integral_nonneg fun _ => norm_nonneg _⟩) (g ⋆ f) := by
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have he := hgc.convolutionExists_left_of_continuous_right
    (ContinuousLinearMap.lsmul ℝ ℝ) hgi.locallyIntegrable hf.continuous
  have hei (x : ℝ) : Integrable (fun t => g t * f (x - t)) := by
    simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using he x
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(g ⋆ f) x - (g ⋆ f) y‖ ≤ _
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub (hei x) (hei y)]
  simp_rw [← mul_sub]
  calc
    ‖∫ t, g t * (f (x - t) - f (y - t))‖ ≤
        ∫ t, ‖g t‖ * ((c : ℝ) * dist x y) := by
      apply norm_integral_le_of_norm_le (hgi.norm.mul_const _)
      filter_upwards with t
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [← dist_eq_norm, dist_sub_right] using hf.dist_le_mul (x-t) (y-t)
    _ = _ := by
      rw [integral_mul_const]
      simp only [NNReal.coe_mul, NNReal.coe_mk]
      ring
/-- The derivative of a compact-kernel convolution is bounded by the Lipschitz
constant times the integral of the kernel norm. -/
private lemma abs_deriv_convolution_le {g f : ℝ → ℝ} {c : ℝ≥0}
    (hg : Continuous g) (hgc : HasCompactSupport g) (hf : LipschitzWith c f) (t : ℝ) :
    |deriv (g ⋆ f) t| ≤ (c : ℝ) * ∫ u, ‖g u‖ := by
  simpa only [Real.norm_eq_abs, NNReal.coe_mul, NNReal.coe_mk] using
    norm_deriv_le_of_lipschitz (x₀ := t) (lipschitzWith_convolution_left hg hgc hf)
/-- At unit scale, one smooth approximation has bounds on every positive derivative.
[OD14, Prop. 11.58]

**Proof sketch.** Convolve with a normalized smooth bump supported in the unit ball.
The Lipschitz estimate bounds the approximation error. Transfer iterated derivatives
to the kernel, then use the Lipschitz constant of each derivative convolution to
bound its next derivative. The kernel and all constants are fixed independently
of the function. -/
private theorem exists_unit_smooth_lipschitz_approximation :
    ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
      ∀ (c : ℝ≥0) (ψ : ℝ → ℝ), LipschitzWith c ψ →
        ∃ ψs : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψs ∧
          (∀ t, |ψ t - ψs t| ≤ (c : ℝ)) ∧
          ∀ k : ℕ, 1 ≤ k → ∀ t,
            |iteratedDeriv k ψs t| ≤ C k * (c : ℝ) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let K := b.normed volume
  have hKc : HasCompactSupport K := b.hasCompactSupport_normed
  have hK : ContDiff ℝ (↑(⊤ : ℕ∞)) K := b.contDiff_normed
  refine ⟨fun k => (∫ u, ‖iteratedDeriv (k - 1) K u‖) + 1,
    fun k => by positivity, ?_⟩
  intro c ψ hψ
  refine ⟨K ⋆ ψ, hKc.contDiff_convolution_left _ hK hψ.continuous.locallyIntegrable, ?_, ?_⟩
  · intro t
    have h := b.dist_normed_convolution_le (μ := volume) hψ.continuous.aestronglyMeasurable
      (x₀ := t) (ε := (c : ℝ)) (fun x hx => by
        change dist x t < 1 at hx
        calc
          dist (ψ x) (ψ t) ≤ (c : ℝ) * dist x t := hψ.dist_le_mul x t
          _ ≤ (c : ℝ) := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.le c.property)
    simpa only [Real.dist_eq, abs_sub_comm] using h
  · intro k hk t
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [iteratedDeriv_succ,
      iteratedDeriv_convolution_compact_left hKc hK hψ.continuous.locallyIntegrable]
    have hd := abs_deriv_convolution_le
      ((contDiff_iteratedDeriv_smooth hK m).continuous)
      (compactSupport_iteratedDeriv hKc m) hψ t
    simp only [Nat.succ_sub_one]
    exact hd.trans (by
      calc
        _ ≤ (c : ℝ) * ((∫ u, ‖iteratedDeriv m K u‖) + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) c.property
        _ = _ := by ring)

/-- A unit-scale smooth approximation with uniform derivative bounds rescales
to every positive width, with the expected inverse powers of that width.
[OD14, Prop. 11.58, scaling step]

**Proof sketch.** Apply the unit-scale result to the function at dilated input.
Compose the output with the inverse dilation; the chain rule contributes one
inverse scale factor per derivative. -/
private theorem rescale_smooth_lipschitz_approximation (C : ℕ → ℝ)
    (hunit : ∀ (c : ℝ≥0) (ψ : ℝ → ℝ), LipschitzWith c ψ →
      ∃ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ ∧
        (∀ t, |ψ t - φ t| ≤ (c : ℝ)) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ t, |iteratedDeriv k φ t| ≤ C k * (c : ℝ)) :
    ∀ (c : ℝ≥0) (ψ : ℝ → ℝ), LipschitzWith c ψ → ∀ η : ℝ, 0 < η →
      ∃ ψs : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψs ∧
        (∀ t, |ψ t - ψs t| ≤ (c : ℝ) * η) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ t,
          |iteratedDeriv k ψs t| ≤ C k * (c : ℝ) / η ^ (k - 1) := by
  intro c ψ hψ η hη
  let d : ℝ≥0 := ⟨η, hη.le⟩
  have hscaled : LipschitzWith (c * d) (fun t : ℝ => ψ (η * t)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    calc
      _ ≤ (c : ℝ) * dist (η * x) (η * y) := hψ.dist_le_mul _ _
      _ = _ := by
        simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hη, NNReal.coe_mul,
          show (d : ℝ) = η from rfl]
        ring
  obtain ⟨φ, hφ, happ, hbound⟩ := hunit (c * d) (fun t => ψ (η * t)) hscaled
  refine ⟨fun t => φ (η⁻¹ * t), hφ.comp (contDiff_const.mul contDiff_id), ?_, ?_⟩
  · intro t
    simpa only [NNReal.coe_mul, mul_inv_cancel_left₀ hη.ne', show (d : ℝ) = η from rfl] using
      happ (η⁻¹ * t)
  · intro k hk t
    rw [iteratedDeriv_comp_const_mul (hφ.of_le (by exact_mod_cast le_top)) η⁻¹]
    simp only [abs_mul, abs_pow, abs_inv, abs_of_pos hη]
    calc
      _ ≤ η⁻¹ ^ k * (C k * (c * d : ℝ≥0)) :=
        mul_le_mul_of_nonneg_left (hbound k hk (η⁻¹ * t)) (by positivity)
      _ = C k * (c : ℝ) / η ^ (k - 1) := by
        simp only [NNReal.coe_mul, show (d : ℝ) = η from rfl]
        rw [inv_pow, ← div_eq_inv_mul]
        have he : η ^ k = η ^ (k - 1) * η := by
          rw [← pow_succ]
          congr 1
          omega
        rw [he]
        field_simp

/-- Every Lipschitz real function has one smooth approximation with simultaneous
bounds at all positive derivative orders. [OD14, Prop. 11.58]

**Proof sketch.** Fix the constants from unit-scale bump convolution and rescale
the approximation to the desired positive width. -/
theorem exists_smooth_lipschitz_approximation :
    ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
      ∀ (c : ℝ≥0) (ψ : ℝ → ℝ), LipschitzWith c ψ → ∀ η : ℝ, 0 < η →
        ∃ ψs : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψs ∧
          (∀ t, |ψ t - ψs t| ≤ (c : ℝ) * η) ∧
          ∀ k : ℕ, 1 ≤ k → ∀ t,
            |iteratedDeriv k ψs t| ≤ C k * (c : ℝ) / η ^ (k - 1) :=
  (by
  obtain ⟨C, hC, hunit⟩ := exists_unit_smooth_lipschitz_approximation
  exact ⟨C, hC, rescale_smooth_lipschitz_approximation C hunit⟩
)

end BooleanAnalysis.GaussianSpace.Invariance
