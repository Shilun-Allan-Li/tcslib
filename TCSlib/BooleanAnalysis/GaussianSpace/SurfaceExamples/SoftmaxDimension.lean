/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceExamples.Softmax
import TCSlib.BooleanAnalysis.GaussianSpace.RadialIntegration
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Dimension bound for smooth Gaussian polytope indicators

## Main definitions

The soft halfspace weights are damped away from the boundary and weighted
according to their offsets.

## Main results

The eventual Gaussian expected gradient length of the soft indicator is at
most `4R + √(2n)/R` for every `R ≥ 1`. This is a smooth form of Ball's
convex Gaussian perimeter estimate.

## References

* [Bal93] K. Ball, The reverse isoperimetric problem for Gaussian measure,
  Discrete and Computational Geometry 10 (1993), 411–420, Theorem 4.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace BooleanAnalysis.GaussianSpace

open ThresholdFunctions

namespace PolytopeSoftmax

variable {ι : Type*} {n : ℕ} [Fintype ι]
variable (a : ι → Fin n → ℝ) (t : ι → ℝ) (β d : ℝ)
variable (ha : ∀ j, ∑ i, a j i ^ 2 = 1)
local notation "γ" => (Measure.pi fun _ : Fin n => standardGaussianMeasure)

private local instance : IsProbabilityMeasure standardGaussianMeasure :=
  standardGaussianMeasure_eq ▸ inferInstance

private noncomputable def height (x : Fin n → ℝ) : ℝ :=
  -Real.log (inside a t β d x) / β

private lemma height_nonneg (hβ : 0 < β) (x : Fin n → ℝ) : 0 ≤ height a t β d x :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos (inside_pos a t β d x).le
    (inside_mem_Icc a t β d x).2)) hβ.le

private lemma hasFDerivAt_height (hβ : 0 < β) (x : Fin n → ℝ) :
    HasFDerivAt (height a t β d) (meanForm a t β d x) x := by
  have h := (((hasFDerivAt_inside a t β d x).log
    (inside_pos a t β d x).ne').neg).const_smul β⁻¹
  convert h using 1
  · funext y
    simp [height, div_eq_mul_inv, mul_comm]
  · ext y
    simp only [differential_eq_meanForm, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
      smul_eq_mul]
    field_simp [hβ.ne', (inside_pos a t β d x).ne']

private noncomputable def dampedWeight (j : ι) (x : Fin n → ℝ) : ℝ :=
  Real.exp (-height a t β d x) * weight a t β d j x

private lemma dampedWeight_mem (hβ : 0 < β) (j : ι) (x : Fin n → ℝ) :
    dampedWeight a t β d j x ∈ Set.Icc (0 : ℝ) (weight a t β d j x) :=
  ⟨mul_nonneg (Real.exp_pos _).le (weight_nonneg a t β d j x),
    mul_le_of_le_one_left (weight_nonneg a t β d j x)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (height_nonneg a t β d hβ x)))⟩

private noncomputable def dampedDerivative (j : ι) (x : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  dampedWeight a t β d j x • (β • linearForm a j - (β + 1) • meanForm a t β d x)

private lemma hasFDerivAt_dampedWeight (hβ : 0 < β) (j : ι) (x : Fin n → ℝ) :
    HasFDerivAt (dampedWeight a t β d j) (dampedDerivative a t β d j x) x := by
  convert ((hasFDerivAt_height a t β d hβ x).neg.exp).mul
    (hasFDerivAt_weight a t β d j x) using 1
  ext y
  simp only [dampedDerivative, dampedWeight, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
    smul_eq_mul, Pi.neg_apply]
  ring

private lemma continuous_dampedWeight (hβ : 0 < β) (j : ι) :
    Continuous (dampedWeight a t β d j) :=
  (show Differentiable ℝ _ from
    fun x => (hasFDerivAt_dampedWeight a t β d hβ j x).differentiableAt).continuous

private lemma continuous_dampedDerivative (hβ : 0 < β) (j : ι) :
    Continuous (dampedDerivative a t β d j) :=
  (continuous_dampedWeight a t β d hβ j).smul
    (continuous_const.sub (continuous_const.smul (continuous_meanForm a t β d)))

include ha in
private lemma abs_dampedDerivative_le (hβ : 0 < β) (j : ι) (i : Fin n) (x : Fin n → ℝ) :
    |dampedDerivative a t β d j x (Pi.single i 1)| ≤ 2 * β + 1 := by
  have hg := dampedWeight_mem a t β d hβ j x
  simp only [dampedDerivative, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    smul_eq_mul, linearForm_single, abs_mul, abs_of_nonneg hg.1]
  calc
    _ ≤ |β * a j i - (β + 1) * meanForm a t β d x (Pi.single i 1)| :=
      mul_le_of_le_one_left (abs_nonneg _) (hg.2.trans (weight_le_one a t β d j x))
    _ ≤ |β * a j i| + |(β + 1) * meanForm a t β d x (Pi.single i 1)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_pos hβ, abs_of_nonneg (by positivity : 0 ≤ β + 1)]
      linarith [mul_le_of_le_one_right hβ.le (abs_coord_le a j i (ha j)),
        mul_le_of_le_one_right (show 0 ≤ β + 1 by positivity) (norm_coeff_le a t β d ha x i)]

private lemma integrable_bounded_mul_coord {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) (hbound : ∀ x, |f x| ≤ 1) :
    Integrable (fun x => x i * f x) (Measure.pi fun _ => standardGaussianMeasure) := by
  refine (integrable_gaussianLinearMap (ContinuousLinearMap.proj i)).mono
    (((continuous_apply i).mul hf).aestronglyMeasurable) ?_
  filter_upwards [] with x
  rw [norm_mul, Real.norm_eq_abs (f x)]
  exact mul_le_of_le_one_right (norm_nonneg _) (hbound x)

private lemma dampedDerivative_expand (j : ι) (x : Fin n → ℝ) : dampedDerivative a t β d j x (a j) =
    ∑ i, a j i * dampedDerivative a t β d j x (Pi.single i 1) := by
  convert (dampedDerivative a t β d j x).toLinearMap.pi_apply_eq_sum_univ (a j) using 1
  apply Finset.sum_congr rfl
  intro i _
  have hunit : (Pi.single i (1 : ℝ) : Fin n → ℝ) = (fun k => if i = k then 1 else 0) := by
    funext k
    simp [Pi.single_apply, eq_comm]
  rw [hunit]
  rfl

include ha in
private lemma integral_derivative_dampedWeight (hβ : 0 < β) (j : ι) :
    (∫ x, dampedDerivative a t β d j x (a j) ∂γ) =
      ∫ x, dampedWeight a t β d j x * linearForm a j x ∂γ := by
  have hdw (x : Fin n → ℝ) : |dampedWeight a t β d j x| ≤ 1 := by
    have h := dampedWeight_mem a t β d hβ j x
    rw [abs_of_nonneg h.1]
    exact h.2.trans (weight_le_one a t β d j x)
  have hi (i : Fin n) :
      Integrable (fun x => dampedDerivative a t β d j x (Pi.single i 1)) γ :=
    (integrable_const _).mono'
      (((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
        (continuous_dampedDerivative a t β d hβ j)).aestronglyMeasurable)
      (Eventually.of_forall (abs_dampedDerivative_le a t β d ha hβ j i))
  have hr (i : Fin n) : Integrable (fun x => x i * dampedWeight a t β d j x) γ :=
    integrable_bounded_mul_coord i (continuous_dampedWeight a t β d hβ j) hdw
  have hcoordinate (i : Fin n) :
      (∫ x, dampedDerivative a t β d j x (Pi.single i 1) ∂γ) =
        ∫ x, x i * dampedWeight a t β d j x ∂γ := by
    refine integral_coordinate_derivative_gaussianPi i _ _ (fun x => ?_)
      ((integrable_const (1 : ℝ)).mono'
        (continuous_dampedWeight a t β d hβ j).aestronglyMeasurable (Eventually.of_forall hdw))
      (hi i) (hr i)
    simpa only [Function.update_eq_self] using
      (hasFDerivAt_dampedWeight a t β d hβ j (Function.update x i (x i))).comp_hasDerivAt
        (x i) (hasDerivAt_update x i (x i))
  have hright (x : Fin n → ℝ) : dampedWeight a t β d j x * linearForm a j x =
      ∑ i, a j i * (x i * dampedWeight a t β d j x) := by
    rw [linearForm_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [dampedDerivative_expand, hright]
  rw [integral_finset_sum _ (fun i _ => (hi i).const_mul _),
    integral_finset_sum _ (fun i _ => (hr i).const_mul _)]
  simp_rw [integral_const_mul, hcoordinate]

include ha in
private lemma meanForm_eq_normal_le (j : ι) (x : Fin n → ℝ) :
    meanForm a t β d x (a j) ≤ 1 - inside a t β d x := by
  have hdot (k : ι) : linearForm a k (a j) ≤ 1 := by
    rw [linearForm_eq]
    have h := Finset.sum_nonneg (s := Finset.univ)
      (fun i _ => sq_nonneg (a k i - a j i))
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum, ha] at h
    linarith
  rw [meanForm_eq, inside_eq_sub_sum_weights, sub_sub_cancel]
  exact Finset.sum_le_sum fun k _ => mul_le_of_le_one_right
    (weight_nonneg a t β d k x) (hdot k)

include ha in
private lemma dampedDerivative_lower (hβ : 0 < β) (j : ι) (x : Fin n → ℝ) :
    (β * inside a t β d x - 1) * dampedWeight a t β d j x ≤
      dampedDerivative a t β d j x (a j) := by
  simp only [dampedDerivative, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    smul_eq_mul, linearForm_eq, ← pow_two, ha, mul_one]
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (dampedWeight_mem a t β d hβ j x).1
  nlinarith [mul_le_mul_of_nonneg_left (meanForm_eq_normal_le a t β d ha j x)
    (show 0 ≤ β + 1 by positivity), (inside_pos a t β d x).le]


private lemma score_le_of_height (hβ : 0 < β) (hd : d ≤ β) (j : ι) (x : Fin n → ℝ) :
    linearForm a j x ≤ t j + height a t β d x + 1 := by
  have h := Real.log_nonpos (weight_nonneg a t β d j x) (weight_le_one a t β d j x)
  rw [log_weight_eq] at h
  have hh : height a t β d x * β = -Real.log (inside a t β d x) :=
    div_mul_cancel₀ _ hβ.ne'
  have hmul : linearForm a j x * β ≤ (t j + height a t β d x + 1) * β := by
    nlinarith
  exact (mul_le_mul_iff_left₀ hβ).mp hmul

private noncomputable def lowWeight (R b : ℝ) : ℝ := max 0 (1 - b / R)

private lemma lowWeight_nonneg (R b : ℝ) : 0 ≤ lowWeight R b :=
  le_max_left _ _

/-- Damping at height `g` bounds the flux, uniformly even for large negative
support offsets. Complete the square in the support offset and use the
linear lower bound for the exponential at `g / 2`. -/
private lemma discounted_lowWeight_le {R g : ℝ} (hR : 1 ≤ R) (hg : 0 ≤ g) (b : ℝ) :
    Real.exp (-g) * lowWeight R b * (b + g + 2) ≤ 3 * R := by
  have hRp : 0 < R := by linarith
  by_cases hb : R ≤ b
  · rw [lowWeight, max_eq_left (by
      have := (le_div_iff₀ hRp).mpr (by simpa using hb : 1 * R ≤ b)
      linarith)]
    simp
    linarith
  · rw [lowWeight, max_eq_right (by
      have := (div_le_iff₀ hRp).mpr (show b ≤ 1 * R by simpa using (le_of_not_ge hb))
      linarith)]
    have hsq : (1 - b / R) * (b + g + 2) ≤ (R + g + 2)^2 / (4 * R) := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * R)).mpr
      field_simp
      nlinarith [sq_nonneg (R - 2*b - g - 2)]
    have hlin : R + g + 2 ≤ 3 * R * Real.exp (g / 2) := by
      have aux := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (g / 2))
        (show 0 ≤ 3 * R by positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr hR) hg]
    calc
      _ = Real.exp (-g) * ((1 - b / R) * (b + g + 2)) := mul_assoc _ _ _
      _ ≤ Real.exp (-g) * ((R + g + 2)^2 / (4 * R)) :=
        mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
      _ ≤ Real.exp (-g) * ((3 * R * Real.exp (g / 2))^2 / (4 * R)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity : 0 ≤ R + g + 2) hlin 2) (by positivity))
          (Real.exp_pos _).le
      _ = 9 * R / 4 := by
        rw [mul_pow, ← Real.exp_nat_mul, show (↑(2 : ℕ) : ℝ) * (g / 2) = g by ring]
        rw [div_eq_mul_inv, ← mul_assoc, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          mul_one]
        field_simp
        ring
      _ ≤ _ := by linarith

private lemma integrable_dampedWeight_mul_linearForm (hβ : 0 < β) (j : ι) :
    Integrable (fun x => dampedWeight a t β d j x * linearForm a j x) γ := by
  apply (integrable_gaussianLinearMap (linearForm a j)).mono
    (((continuous_dampedWeight a t β d hβ j).mul (linearForm a j).continuous).aestronglyMeasurable)
  filter_upwards [] with x
  rw [norm_mul, Real.norm_of_nonneg (dampedWeight_mem a t β d hβ j x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) ((dampedWeight_mem a t β d hβ j x).2.trans
    (weight_le_one a t β d j x))

private lemma integrable_dampedWeight (hβ : 0 < β) (j : ι) :
    Integrable (dampedWeight a t β d j) γ := by
  refine (integrable_const (1 : ℝ)).mono'
    (continuous_dampedWeight a t β d hβ j).aestronglyMeasurable ?_
  filter_upwards [] with x
  have h := dampedWeight_mem a t β d hβ j x
  rw [Real.norm_of_nonneg h.1]
  exact h.2.trans (weight_le_one a t β d j x)

private lemma integrable_dampedRim (hβ : 0 < β) (j : ι) :
    Integrable (fun x => β * inside a t β d x * dampedWeight a t β d j x) γ := by
  refine (integrable_const β).mono'
    ((continuous_const.mul (continuous_inside a t β d)).mul
      (continuous_dampedWeight a t β d hβ j)).aestronglyMeasurable ?_
  filter_upwards [] with x
  have h := dampedWeight_mem a t β d hβ j x
  have hu := inside_mem_Icc a t β d x
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hβ.le hu.1) h.1)]
  exact (mul_le_of_le_one_right (mul_nonneg hβ.le hu.1)
    (h.2.trans (weight_le_one a t β d j x))).trans (mul_le_of_le_one_right hβ.le hu.2)

include ha in
private lemma integral_dampedRim_le (hβ : 0 < β) (j : ι) :
    (∫ x, β * inside a t β d x * dampedWeight a t β d j x ∂γ) ≤
      ∫ x, dampedWeight a t β d j x * (linearForm a j x + 1) ∂γ := by
  have hw := integrable_dampedWeight a t β d hβ j
  have hintegral (i : Fin n) :
      Integrable (fun x => a j i * dampedDerivative a t β d j x (Pi.single i 1)) γ := by
    apply Integrable.const_mul _ _
    exact (integrable_const _).mono'
      (((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
        (continuous_dampedDerivative a t β d hβ j)).aestronglyMeasurable)
      (Eventually.of_forall (abs_dampedDerivative_le a t β d ha hβ j i))
  have hdi : Integrable (fun x => dampedDerivative a t β d j x (a j)) γ := by
    simp_rw [dampedDerivative_expand]
    exact integrable_finset_sum _ fun i _ => hintegral i
  have h := integral_mono ((integrable_dampedRim a t β d hβ j).sub hw) hdi
    (fun x => by
      simp only [Pi.sub_apply]
      convert dampedDerivative_lower a t β d ha hβ j x using 1
      ring)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_dampedRim a t β d hβ j) hw,
    integral_derivative_dampedWeight a t β d ha hβ j] at h
  simp_rw [mul_add, mul_one]
  rw [integral_add (integrable_dampedWeight_mul_linearForm a t β d hβ j) hw]
  linarith

include ha in
private lemma integral_lowDampedRim_le {R : ℝ} (hR : 1 ≤ R) (hβ : 0 < β) (hd : d ≤ β) :
    (∫ x, ∑ j, lowWeight R (t j) *
      (β * inside a t β d x * dampedWeight a t β d j x) ∂γ) ≤ 3 * R := by
  have hL (j : ι) := integrable_dampedRim a t β d hβ j
  have hU (j : ι) : Integrable
      (fun x => dampedWeight a t β d j x * (linearForm a j x + 1)) γ := by
    simp_rw [mul_add, mul_one]
    exact (integrable_dampedWeight_mul_linearForm a t β d hβ j).add
      (integrable_dampedWeight a t β d hβ j)
  calc
    _ ≤ ∫ x, ∑ j, lowWeight R (t j) *
        (dampedWeight a t β d j x * (linearForm a j x + 1)) ∂γ := by
      rw [integral_finset_sum _ (fun j _ => (hL j).const_mul _),
        integral_finset_sum _ (fun j _ => (hU j).const_mul _)]
      simp only [integral_const_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (integral_dampedRim_le a t β d ha hβ j) (lowWeight_nonneg _ _)
    _ ≤ ∫ x : Fin n → ℝ, 3 * R ∂γ := by
      apply integral_mono (integrable_finset_sum _ fun j _ => (hU j).const_mul _)
        (integrable_const _)
      intro x
      calc
        _ ≤ ∑ j, weight a t β d j x * (3 * R) := by
          apply Finset.sum_le_sum
          intro j _
          refine (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (show linearForm a j x + 1 ≤ t j + height a t β d x + 2 by
                linarith [score_le_of_height a t β d hβ hd j x])
              (dampedWeight_mem a t β d hβ j x).1)
            (lowWeight_nonneg _ _)).trans ?_
          rw [dampedWeight, show lowWeight R (t j) * (Real.exp (-height a t β d x) *
              weight a t β d j x * (t j + height a t β d x + 2)) =
              weight a t β d j x *
                (Real.exp (-height a t β d x) * lowWeight R (t j) *
                  (t j + height a t β d x + 2)) by ring]
          exact mul_le_mul_of_nonneg_left (discounted_lowWeight_le hR
            (height_nonneg a t β d hβ x) (t j)) (weight_nonneg a t β d j x)
        _ ≤ _ := by
          rw [← Finset.sum_mul, ← sub_sub_cancel (a := (1 : ℝ)) (∑ j, weight a t β d j x),
            ← inside_eq_sub_sum_weights]
          exact mul_le_of_le_one_left (by positivity)
            (sub_le_self _ (inside_pos a t β d x).le)
    _ = _ := by simp


private lemma negMulLog_le_one {u : ℝ} (hu : 0 < u) : Real.negMulLog u ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hu)) hu.le
  rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hu.ne', mul_one] at h
  rw [Real.negMulLog_eq_neg]
  linarith

private noncomputable def rimError (R : ℝ) (j : ι) (x : Fin n → ℝ) : ℝ :=
  lowWeight R (t j) * Real.negMulLog (inside a t β d x) +
    inside a t β d x * Real.negMulLog (weight a t β d j x) / R

private lemma rimError_continuous (R : ℝ) (j : ι) :
    Continuous (rimError a t β d R j) :=
  (continuous_const.mul (Real.continuous_negMulLog.comp (continuous_inside a t β d))).add
    (((continuous_inside a t β d).mul
      (Real.continuous_negMulLog.comp (continuous_weight a t β d j))).div_const _)

private lemma rimError_mem (R : ℝ) (hR : 0 < R) (j : ι) (x : Fin n → ℝ) :
    rimError a t β d R j x ∈ Set.Icc 0 (lowWeight R (t j) + 1 / R) := by
  have hu := inside_mem_Icc a t β d x
  have hw := Real.negMulLog_nonneg (weight_nonneg a t β d j x) (weight_le_one a t β d j x)
  constructor
  · exact add_nonneg
      (mul_nonneg (lowWeight_nonneg _ _) (Real.negMulLog_nonneg hu.1 hu.2))
      (div_nonneg (mul_nonneg hu.1 hw) hR.le)
  · apply add_le_add
    · exact mul_le_of_le_one_right (lowWeight_nonneg _ _)
        (negMulLog_le_one (inside_pos a t β d x))
    · exact div_le_div_of_nonneg_right (mul_le_one₀ hu.2 hw
        (negMulLog_le_one (weight_pos a t β d j x))) hR.le

private lemma tendsto_integral_rimError (R : ℝ) (hR : 0 < R) (j : ι) :
    Tendsto (fun k : ℕ => ∫ x, rimError a t ((k + 1 : ℝ)^2) (k + 1) R j x ∂γ)
      atTop (𝓝 0) := by
  rw [← integral_zero (μ := (γ : Measure (Fin n → ℝ))) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence
    (fun _ => lowWeight R (t j) + 1 / R)
    (fun k => (rimError_continuous a t _ _ R j).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · have h := rimError_mem a t ((k + 1 : ℝ)^2) (k + 1) R hR j x
    simpa only [Real.norm_of_nonneg h.1] using h.2
  let U (k : ℕ) := inside a t ((k + 1 : ℝ)^2) (k + 1) x
  let W (k : ℕ) := weight a t ((k + 1 : ℝ)^2) (k + 1) j x
  have hW0 (k : ℕ) : 0 ≤ W k := weight_nonneg a t _ _ j x
  have hU (k : ℕ) := inside_mem_Icc a t ((k + 1 : ℝ)^2) (k + 1) x
  have hE (k : ℕ) : 0 ≤ Real.negMulLog (W k) :=
    Real.negMulLog_nonneg (hW0 k) (weight_le_one a t _ _ j x)
  by_cases hx : ∀ j, ∑ i, a j i * x i ≤ t j
  · have hlim : Tendsto U atTop (𝓝 1) := by simpa [hx, U] using tendsto_inside a t x
    have hlimW : Tendsto W atTop (𝓝 0) := squeeze_zero hW0
      (fun k => weight_le_complement a t _ _ j x) (by simpa using hlim.const_sub (1 : ℝ))
    have h₁ := (Real.continuous_negMulLog.continuousAt.tendsto.comp hlim).const_mul
      (lowWeight R (t j))
    have h₂ := (hlim.mul (Real.continuous_negMulLog.continuousAt.tendsto.comp hlimW)).div_const R
    simpa only [rimError, Function.comp_def, Real.negMulLog_one, Real.negMulLog_zero,
      mul_zero, one_mul, zero_div, add_zero] using h₁.add h₂
  · have hlim : Tendsto U atTop (𝓝 0) := by simpa [hx, U] using tendsto_inside a t x
    have hlimProduct : Tendsto (fun k => U k * Real.negMulLog (W k)) atTop (𝓝 0) :=
      squeeze_zero (fun k => mul_nonneg (hU k).1 (hE k))
        (fun k => mul_le_of_le_one_right (hU k).1 (negMulLog_le_one (weight_pos a t _ _ j x)))
        hlim
    have h₁ := (Real.continuous_negMulLog.continuousAt.tendsto.comp hlim).const_mul
      (lowWeight R (t j))
    simpa only [rimError, Function.comp_def, Real.negMulLog_zero, mul_zero, zero_div,
      add_zero] using h₁.add (hlimProduct.div_const R)

private lemma rim_le_damped_add_radial {R : ℝ} (hR : 0 < R) (hβ : 0 < β)
    (hd : 0 ≤ d) (j : ι) (x : Fin n → ℝ) :
    β * inside a t β d x * weight a t β d j x ≤
      lowWeight R (t j) * (β * inside a t β d x * dampedWeight a t β d j x) +
      (β * inside a t β d x * weight a t β d j x * linearForm a j x) / R +
      rimError a t β d R j x := by
  let u := inside a t β d x
  let w := weight a t β d j x
  let g := height a t β d x
  let q := lowWeight R (t j)
  have hu : 0 < u := inside_pos a t β d x
  have hw : 0 < w := weight_pos a t β d j x
  have hg : 0 ≤ g := height_nonneg a t β d hβ x
  have hlog : β * g = -Real.log u := mul_div_cancel₀ _ hβ.ne'
  have hdamp : β * u * w ≤ β * u * dampedWeight a t β d j x +
      Real.negMulLog u := by
    have h := Real.add_one_le_exp (-g)
    have h' := mul_le_mul_of_nonneg_left (show 1 - Real.exp (-g) ≤ g by linarith)
      (mul_nonneg hβ.le hu.le)
    have h'' := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg hβ.le hu.le) (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hg)))) (weight_le_one a t β d j x)
    change β * u * w ≤ β * u * (Real.exp (-g) * w) + Real.negMulLog u
    rw [Real.negMulLog_eq_neg]
    linear_combination h'' + h' + u * hlog
  have hscore : β * t j ≤ β * linearForm a j x - Real.log w := by
    have h := log_weight_eq a t β d j x
    change Real.log w = β * (linearForm a j x - t j) - d + Real.log u at h
    linarith [Real.log_nonpos hu.le (inside_mem_Icc a t β d x).2]
  have hq : 1 ≤ q + t j / R := by
    have h : 1 - t j / R ≤ q := le_max_right 0 _
    linarith
  have h := mul_le_mul_of_nonneg_right hq (mul_nonneg (mul_nonneg hβ.le hu.le) hw.le)
  have hscore' := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hscore (mul_nonneg hu.le hw.le)) hR.le
  have hdamp' := mul_le_mul_of_nonneg_left hdamp (lowWeight_nonneg R (t j))
  change β * u * w ≤ q * (β * u * dampedWeight a t β d j x) +
    (β * u * w * linearForm a j x) / R + (q * Real.negMulLog u + u * Real.negMulLog w / R)
  simp only [Real.negMulLog_eq_neg] at hdamp' ⊢
  linear_combination h + hscore' + hdamp'


include ha in
private lemma gradient_le_damped_add_radial {R : ℝ} (hR : 0 < R) (hβ : 0 < β) (hd : 0 ≤ d)
    (x : Fin n → ℝ) :
    Real.sqrt (∑ i, (differential a t β d x (Pi.single i 1)) ^ 2) ≤
      (∑ j, lowWeight R (t j) * (β * inside a t β d x * dampedWeight a t β d j x)) +
      (-(differential a t β d x x)) / R + ∑ j, rimError a t β d R j x := by
  calc
    _ ≤ ∑ j, β * inside a t β d x * weight a t β d j x :=
      differential_norm_le_weightSum a t β d ha hβ.le x
    _ ≤ ∑ j, (lowWeight R (t j) * (β * inside a t β d x * dampedWeight a t β d j x) +
        (β * inside a t β d x * weight a t β d j x * linearForm a j x) / R +
        rimError a t β d R j x) :=
      Finset.sum_le_sum (fun j _ => rim_le_damped_add_radial a t β d hR hβ hd j x)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_div, mul_assoc, ← Finset.mul_sum,
        ← meanForm_eq, differential_eq_meanForm, ContinuousLinearMap.smul_apply, smul_eq_mul, neg_mul,
        neg_neg]

include ha in
private lemma integral_gradient_dimension_le {R : ℝ} (hR : 1 ≤ R) (hβ : 0 < β)
    (hd₀ : 0 ≤ d) (hd₁ : d ≤ β) :
    (∫⁻ x, ENNReal.ofReal (Real.sqrt (∑ i, (differential a t β d x (Pi.single i 1)) ^ 2))
      ∂γ) ≤ ENNReal.ofReal (3*R + Real.sqrt (2 * (n : ℝ)) / R +
        ∑ j, ∫ x, rimError a t β d R j x ∂γ) := by
  have hRp : 0 < R := by linarith
  let G (x : Fin n → ℝ) := Real.sqrt (∑ i, (differential a t β d x (Pi.single i 1)) ^ 2)
  have hG : Integrable G γ := by
    have hc : Continuous G := by
      apply (continuous_finset_sum _ fun i _ =>
        (((continuous_differential a t β d).clm_apply continuous_const).pow 2)).sqrt
    refine (integrable_const β).mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    change ‖Real.sqrt (∑ i, (differential a t β d x (Pi.single i 1)) ^ 2)‖ ≤ β
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact differential_norm_le_scale a t β d ha hβ.le x
  have hRim := integrable_finset_sum (μ := (γ : Measure (Fin n → ℝ))) Finset.univ
    (fun j _ => (integrable_dampedRim a t β d hβ j).const_mul (lowWeight R (t j)))
  have hRad := (integrable_neg_radial_derivative a t β d ha hβ).div_const R
  have hRimRad : Integrable (fun x =>
      (∑ j, lowWeight R (t j) * (β * inside a t β d x * dampedWeight a t β d j x)) +
        (-(differential a t β d x x)) / R) γ := hRim.add hRad
  have hError (j : ι) : Integrable (rimError a t β d R j) γ := by
    refine (integrable_const (lowWeight R (t j) + 1/R)).mono'
      (rimError_continuous a t β d R j).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have h := rimError_mem a t β d R hRp j x
    simpa only [Real.norm_of_nonneg h.1] using h.2
  rw [← ofReal_integral_eq_lintegral_ofReal hG (Eventually.of_forall fun x =>
    Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ x, (∑ j, lowWeight R (t j) * (β * inside a t β d x * dampedWeight a t β d j x)) +
        (-(differential a t β d x x)) / R + ∑ j, rimError a t β d R j x ∂γ :=
      integral_mono hG (hRimRad.add (integrable_finset_sum _ (fun j _ => hError j)))
        (gradient_le_damped_add_radial a t β d ha hRp hβ hd₀)
    _ ≤ _ := by
      rw [integral_add hRimRad (integrable_finset_sum _ (fun j _ => hError j)),
        integral_add hRim hRad, integral_div,
        integral_finset_sum _ (fun j _ => hError j)]
      apply add_le_add_right
      apply add_le_add (integral_lowDampedRim_le a t β d ha hR hβ hd₁)
      apply div_le_div_of_nonneg_right _ hRp.le
      refine integral_neg_radial_derivative_gaussianPi_le
        (hasFDerivAt_inside a t β d) (continuous_differential a t β d)
        (inside_mem_Icc a t β d) (abs_differential_coord_le a t β d ha hβ.le)


include ha in
/-- The smooth unit-normal polytope indicators eventually have expected
gradient length at most `4R + √(2n)/R` for any `R ≥ 1`.
[Bal93, Theorem 4]

**Proof sketch.** Weight each soft normal by the positive part of one minus
its offset divided by `R`. Gaussian integration by parts against these weighted
normals, damped away from the boundary, costs at most `3R`. The remaining
contribution is bounded by the expected radial derivative divided by `R`,
which costs at most `√(2n)/R`. The damping and soft weights introduce
entropy terms with integrals tending to zero. -/
lemma eventually_lintegral_gradient_dimension_le {R : ℝ} (hR : 1 ≤ R) :
    ∀ᶠ k : ℕ in atTop, (∫⁻ x, ENNReal.ofReal (Real.sqrt (∑ i,
      (differential a t ((k + 1 : ℝ)^2) (k + 1) x (Pi.single i 1)) ^ 2)) ∂γ) ≤
        ENNReal.ofReal (4 * R + Real.sqrt (2 * (n : ℝ)) / R) := by
  have hRp : 0 < R := by linarith
  have herr : Tendsto (fun k : ℕ => ∑ j,
      ∫ x, rimError a t ((k + 1 : ℝ)^2) (k + 1) R j x ∂γ) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun j _ =>
      tendsto_integral_rimError a t R hRp j)
  filter_upwards [herr.eventually (gt_mem_nhds hRp)] with k hk
  have hβ : 0 < ((k : ℝ) + 1)^2 := by positivity
  have hd₁ : (k : ℝ) + 1 ≤ ((k : ℝ) + 1)^2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact (integral_gradient_dimension_le a t _ _ ha hR hβ (by positivity) hd₁).trans
    (ENNReal.ofReal_le_ofReal (by linarith))

end PolytopeSoftmax
end BooleanAnalysis.GaussianSpace
