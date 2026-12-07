/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.GaussianSpace.Borell.Integration
import TCSlib.BooleanAnalysis.GaussianSpace.ProductDensity
import Mathlib.Probability.Moments.Variance

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Moments of the squared Gaussian norm

## Main definitions

The squared Euclidean norm is the sum of the coordinate squares.

## Main results

The standard Gaussian has fourth moment three, and the squared Euclidean norm
of a standard Gaussian vector has mean `n` and variance `2n`.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.1, Gaussian integration by parts.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace BooleanAnalysis.GaussianSpace

open ThresholdFunctions

private local instance : IsProbabilityMeasure standardGaussianMeasure :=
  standardGaussianMeasure_eq ▸ inferInstance

private lemma memLp_standardGaussian_id (p : ℕ) :
    MemLp (id : ℝ → ℝ) p standardGaussianMeasure := by
  rw [standardGaussianMeasure_eq]
  exact memLp_id_gaussianReal' p (by simp)

/-- The fourth standard Gaussian moment is three, by integration by parts
applied to the cube. [OD14, §11.1, Gaussian integration by parts] -/
lemma integral_fourth_standardGaussian :
    (∫ x : ℝ, x ^ 4 ∂standardGaussianMeasure) = 3 := by
  have hpow (p : ℕ) : Integrable (fun x : ℝ => x ^ p) standardGaussianMeasure := by
    apply ((memLp_standardGaussian_id p).integrable_norm_pow').mono' (by fun_prop)
    filter_upwards [] with x
    simp only [Real.norm_eq_abs, abs_pow, id_eq, le_refl]
  have h := integral_derivative_standardGaussian (fun x => x ^ 3) (fun x => 3 * x ^ 2)
    (fun x => by simpa using hasDerivAt_pow 3 x)
    (hpow 3) ((hpow 2).const_mul 3)
    (by convert hpow 4 using 1; funext x; ring)
  simp_rw [show (fun x : ℝ => x * x ^ 3) = (fun x : ℝ => x ^ 4) by funext x; ring,
    integral_const_mul] at h
  rw [← h, standardGaussianMeasure_eq]
  have h₂ := integral_centered_sq_gaussianReal 0 1
  simpa using h₂

private lemma memLp_sq_standardGaussian :
    MemLp (fun x : ℝ => x ^ 2) 2 standardGaussianMeasure := by
  have hdiv : (4 : ENNReal) / 2 = 2 := by
    rw [show (4 : ENNReal) = 2 * 2 by norm_num]
    exact ENNReal.mul_div_cancel_right (by norm_num) ENNReal.ofNat_ne_top
  have h := (memLp_standardGaussian_id 4).norm_rpow_div (2 : ENNReal)
  simpa [hdiv, Real.norm_eq_abs, Real.rpow_natCast, sq_abs] using h

/-- The squared Euclidean norm of a vector of independent standard Gaussians
is square-integrable. -/
lemma memLp_sum_sq_gaussianPi {n : ℕ} :
    MemLp (fun x : Fin n → ℝ => ∑ i, x i ^ 2) 2
      (Measure.pi fun _ => standardGaussianMeasure) := by
  exact memLp_finset_sum _ fun i _ =>
    memLp_sq_standardGaussian.comp_measurePreserving (measurePreserving_eval _ i)

/-- The squared Euclidean norm of a standard Gaussian vector has mean equal to
its dimension. [OD14, §11.1, Gaussian moments] -/
lemma integral_sum_sq_gaussianPi {n : ℕ} :
    (∫ x : Fin n → ℝ, ∑ i, x i ^ 2 ∂(Measure.pi fun _ => standardGaussianMeasure)) = n := by
  rw [integral_finset_sum]
  · simp only [standardGaussianMeasure_eq]
    simp_rw [show ∀ (i : Fin n), (∫ x : Fin n → ℝ, x i ^ 2
        ∂(Measure.pi fun _ => gaussianReal 0 1)) = 1 from fun i => by
      simpa using integral_centered_sq_gaussianCoordinate (fun _ : Fin n => 0) 1 i]
    simp
  · intro i _
    exact (memLp_sq_standardGaussian.comp_measurePreserving
      (measurePreserving_eval _ i)).integrable (by norm_num)

private lemma variance_sq_standardGaussian :
    variance (fun x : ℝ => x ^ 2) standardGaussianMeasure = 2 := by
  rw [variance_eq_sub memLp_sq_standardGaussian]
  change (∫ x : ℝ, (x ^ 2) ^ 2 ∂standardGaussianMeasure) -
    (∫ x : ℝ, x ^ 2 ∂standardGaussianMeasure) ^ 2 = 2
  rw [show (fun x : ℝ => (x ^ 2) ^ 2) = (fun x : ℝ => x ^ 4) by funext x; ring,
    integral_fourth_standardGaussian, standardGaussianMeasure_eq]
  have h := integral_centered_sq_gaussianReal 0 1
  simp only [sub_zero, NNReal.coe_one] at h
  rw [h]
  norm_num

/-- The squared Euclidean norm of a standard Gaussian vector has variance
twice its dimension.

**Proof sketch.** Each coordinate square has variance two by its second and
fourth moments. The coordinate squares are independent, so variances add. -/
lemma variance_sum_sq_gaussianPi {n : ℕ} :
    variance (fun x : Fin n → ℝ => ∑ i, x i ^ 2)
      (Measure.pi fun _ => standardGaussianMeasure) = 2 * n := by
  let X (i : Fin n) (x : Fin n → ℝ) := x i ^ 2
  let μ := Measure.pi fun _ : Fin n => standardGaussianMeasure
  have hindep : iIndepFun X μ := iIndepFun_pi (X := fun (_ : Fin n) (x : ℝ) => x ^ 2)
    (fun _ => (by fun_prop : Measurable fun x : ℝ => x ^ 2).aemeasurable)
  change variance (fun x => ∑ i, X i x) μ = _
  rw [show (fun x => ∑ i, X i x) = ∑ i, X i by funext x; rw [Finset.sum_apply]]
  rw [IndepFun.variance_sum (X := X) (s := Finset.univ)
    (fun i _ => memLp_sq_standardGaussian.comp_measurePreserving (measurePreserving_eval _ i))
    (fun i _ j _ hij => hindep.indepFun hij)]
  calc
    _ = ∑ _ : Fin n, (2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact ((measurePreserving_eval (fun _ : Fin n => standardGaussianMeasure) i).variance_fun_comp
        (by fun_prop : AEMeasurable (fun x : ℝ => x ^ 2) standardGaussianMeasure)).trans
        variance_sq_standardGaussian
    _ = _ := by simp [mul_comm]

end BooleanAnalysis.GaussianSpace
