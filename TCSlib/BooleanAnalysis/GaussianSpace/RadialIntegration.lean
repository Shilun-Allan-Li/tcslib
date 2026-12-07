/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.GaussianSpace.GaussianMoments
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Const

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Radial Gaussian integration by parts

## Main definitions

The radial derivative evaluates the Fréchet derivative of a function at its
position vector.

## Main results

* `integral_neg_radial_derivative_gaussianPi`: Gaussian integration by parts
  for the radial derivative.
* `integral_neg_radial_derivative_gaussianPi_le`: a dimension-dependent upper
  bound for functions valued in the unit interval.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.1, Gaussian integration by parts.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace BooleanAnalysis.GaussianSpace
open ThresholdFunctions

variable {n : ℕ}
local notation "γ" => (Measure.pi fun _ : Fin n => standardGaussianMeasure)
private local instance : IsProbabilityMeasure standardGaussianMeasure :=
  standardGaussianMeasure_eq ▸ inferInstance

/-- A bounded continuous multiplier preserves real integrability. -/
private lemma integrable_bounded_mul {f g : (Fin n → ℝ) → ℝ} {K : ℝ}
    (hf : Integrable f γ) (hg : Continuous g) (hK : ∀ x, ‖g x‖ ≤ K) :
    Integrable (fun x => f x * g x) γ := by
  apply (hf.norm.mul_const K).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards [] with x
  change ‖f x * g x‖ ≤ ‖f x‖ * K
  simpa only [norm_mul] using mul_le_mul_of_nonneg_left (hK x) (norm_nonneg (f x))

/-- A standard Gaussian coordinate has a finite second moment. -/
private lemma gaussian_coordinate_memLp_two (i : Fin n) :
    MemLp (fun x : Fin n → ℝ => x i) 2 γ := by
  have h : MemLp (id : ℝ → ℝ) 2 standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    exact memLp_id_gaussianReal' 2 (by norm_num)
  exact h.comp_measurePreserving (measurePreserving_eval _ i)

/-- Transfer the Gaussian radial derivative to multiplication by the
centered squared Euclidean norm. [OD14, §11.1, Gaussian integration by parts]

**Proof sketch.** Apply the coordinate integration-by-parts formula to
the product of the function and the coordinate. Sum over coordinates,
using the coordinate basis to expand the radial derivative. -/
lemma integral_neg_radial_derivative_gaussianPi
    {u : (Fin n → ℝ) → ℝ} {L : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ}
    (hderiv : ∀ x, HasFDerivAt u (L x) x) (hL : Continuous L)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) {K : ℝ}
    (hK : ∀ x i, ‖L x (Pi.single i 1)‖ ≤ K) :
    (∫ x, -(L x x) ∂γ) = ∫ x, u x * ((n : ℝ) - ∑ i, x i ^ 2) ∂γ := by
  let D (i : Fin n) (x : Fin n → ℝ) := L x (Pi.single i 1)
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  have hub (x : Fin n → ℝ) : ‖u x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hu x).1]
    exact (hu x).2
  have hui : Integrable u γ :=
    (integrable_const (1 : ℝ)).mono' huc.aestronglyMeasurable
      (.of_forall hub)
  have hfirst (i : Fin n) : Integrable (fun x => x i * D i x) γ :=
    integrable_bounded_mul ((gaussian_coordinate_memLp_two i).integrable (by norm_num))
      (hL.clm_apply continuous_const) (hK · i)
  have hsecond (i : Fin n) : Integrable (fun x => x i ^ 2 * u x) γ :=
    integrable_bounded_mul (gaussian_coordinate_memLp_two i).integrable_sq huc hub
  have hcoordinate (i : Fin n) :
      (∫ x, -(x i * D i x) ∂γ) = ∫ x, u x * (1 - x i ^ 2) ∂γ := by
    have h := integral_coordinate_derivative_gaussianPi i (fun x => x i * u x)
      (fun x => u x + x i * D i x)
      (fun x => by
        have hud : HasDerivAt (fun t => u (Function.update x i t)) (D i x) (x i) := by
          simpa only [Function.update_eq_self] using
            (hderiv (Function.update x i (x i))).comp_hasDerivAt
              (x i) (hasDerivAt_update x i (x i))
        simpa only [Function.update_eq_self, Function.update_self, id_eq, one_mul, add_comm] using
          (hasDerivAt_id (x i)).fun_mul hud)
      (integrable_bounded_mul ((gaussian_coordinate_memLp_two i).integrable (by norm_num)) huc hub)
      (hui.add (hfirst i))
      (by convert hsecond i using 1; funext x; ring)
    simp only [integral_add hui (hfirst i)] at h
    rw [integral_neg]
    calc
      _ = (∫ x, u x ∂γ) - ∫ x, x i ^ 2 * u x ∂γ := by
        rw [show (fun x => x i * (x i * u x)) = (fun x => x i ^ 2 * u x) by
          funext x; ring] at h
        linarith
      _ = _ := by
        rw [← integral_sub hui (hsecond i)]
        congr 1
        funext x
        ring
  have hleft (x : Fin n → ℝ) : -(L x x) = ∑ i, -(x i * D i x) := by
    rw [Finset.sum_neg_distrib]
    congr 1
    calc
      L x x = L x (∑ i, x i • (Pi.single i 1 : Fin n → ℝ)) := by
        congr 1
        ext j
        simp [Pi.single_apply]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, D]
  have hright (x : Fin n → ℝ) :
      u x * ((n : ℝ) - ∑ i, x i ^ 2) = ∑ i, u x * (1 - x i ^ 2) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  simp_rw [hleft, hright]
  have hleft_int (i : Fin n) : Integrable (fun x => -(x i * D i x)) γ := (hfirst i).neg
  have hright_int (i : Fin n) : Integrable (fun x => u x * (1 - x i ^ 2)) γ := by
    convert hui.sub (hsecond i) using 1
    funext x
    change u x * (1 - x i ^ 2) = u x - x i ^ 2 * u x
    ring
  rw [integral_finset_sum _ (fun i _ => hleft_int i),
    integral_finset_sum _ (fun i _ => hright_int i)]
  exact Finset.sum_congr rfl fun i _ => hcoordinate i

/-- A multiplier valued in the unit interval has integral against a statistic
at most the root-mean-square of that statistic.

**Proof sketch.** Bound the integrand by the absolute value of the statistic
and apply Cauchy–Schwarz against the constant one. -/
private lemma integral_mul_le_sqrt_second_moment {u z : (Fin n → ℝ) → ℝ}
    (huc : Continuous u) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (hz : MemLp z 2 γ) :
    (∫ x, u x * z x ∂γ) ≤ Real.sqrt (∫ x, z x ^ 2 ∂γ) := by
  have hub (x : Fin n → ℝ) : ‖u x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hu x).1]
    exact (hu x).2
  calc
    _ ≤ ∫ x, ‖z x‖ ∂γ := by
      refine integral_mono ?_ (hz.integrable (by norm_num)).norm (fun x => ?_)
      · simpa only [mul_comm] using
          integrable_bounded_mul (hz.integrable (by norm_num)) huc hub
      · exact (le_abs_self _).trans (by
          rw [← Real.norm_eq_abs, norm_mul]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hub x) (norm_nonneg (z x)))
    _ ≤ Real.sqrt (∫ x, z x ^ 2 ∂γ) := by
      have hz' : MemLp z (ENNReal.ofReal 2) γ := by simpa using hz
      have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hz'
        (memLp_const (1 : ℝ) : MemLp (fun _ : Fin n → ℝ => (1 : ℝ)) (ENNReal.ofReal 2) γ)
      simpa [Real.sqrt_eq_rpow, Real.rpow_natCast, Real.norm_eq_abs, sq_abs] using h

/-- The Gaussian integral of the negative radial derivative of a function
valued in the unit interval is at most `√(2n)`.
[OD14, §11.1, Gaussian integration by parts and Gaussian moments]

**Proof sketch.** Radial integration by parts transfers the derivative to
multiplication by the centered negative squared norm. Its variance is twice
the dimension. Apply Cauchy–Schwarz with the bounded function. -/
lemma integral_neg_radial_derivative_gaussianPi_le
    {u : (Fin n → ℝ) → ℝ} {L : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ}
    (hderiv : ∀ x, HasFDerivAt u (L x) x) (hL : Continuous L)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) {K : ℝ}
    (hK : ∀ x i, ‖L x (Pi.single i 1)‖ ≤ K) :
    (∫ x, -(L x x) ∂γ) ≤ Real.sqrt (2 * (n : ℝ)) := by
  rw [integral_neg_radial_derivative_gaussianPi hderiv hL hu hK]
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  refine (integral_mul_le_sqrt_second_moment huc hu
    ((memLp_const (n : ℝ)).sub memLp_sum_sq_gaussianPi)).trans_eq ?_
  congr 1
  rw [← variance_sum_sq_gaussianPi (n := n),
    variance_eq_integral (memLp_sum_sq_gaussianPi (n := n)).aemeasurable,
    integral_sum_sq_gaussianPi]
  congr 1
  funext x
  simp only [Pi.sub_apply]
  ring

end BooleanAnalysis.GaussianSpace
