/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.GaussianSpace.Borell.Integration
import TCSlib.BooleanAnalysis.GaussianSpace.SmoothVariation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pi

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Smooth indicators for Gaussian halfspace intersections

## Main definitions

The soft indicator of an intersection of halfspaces is the reciprocal of one
plus the sum of exponentiated constraint violations.

## Main results

The soft indicators converge pointwise to closed polytope membership. Gaussian
integration by parts bounds the expected Euclidean gradient by the expected
weighted score.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.4, Example 11.50.
-/

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BooleanAnalysis.GaussianSpace
open ThresholdFunctions

namespace PolytopeSoftmax

variable {ι : Type*} {n : ℕ}
variable (a : ι → Fin n → ℝ) (t : ι → ℝ)

/-- The continuous linear form given by the normal of constraint `j`. -/
noncomputable def linearForm (j : ι) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, a j i • ContinuousLinearMap.proj i

/-- Evaluate the constraint normal by its coordinate dot product. -/
lemma linearForm_eq (j : ι) (x : Fin n → ℝ) :
    linearForm a j x = ∑ i, a j i * x i := by
  simp [linearForm]

/-- On a coordinate vector the constraint form returns its corresponding coefficient. -/
lemma linearForm_single (j : ι) (i : Fin n) :
    linearForm a j (Pi.single i 1) = a j i := by
  rw [linearForm_eq, Finset.sum_eq_single i] <;> simp_all [Pi.single_eq_of_ne, ne_comm]

variable (β d : ℝ)

private noncomputable def score (j : ι) (x : Fin n → ℝ) : ℝ :=
  Real.exp (β * (linearForm a j x - t j) - d)

variable [Fintype ι]

private noncomputable def mass (x : Fin n → ℝ) : ℝ := ∑ j, score a t β d j x

/-- The weight of a constraint is its exponentiated violation divided by the common partition sum. -/
noncomputable def weight (j : ι) (x : Fin n → ℝ) : ℝ :=
  score a t β d j x / (1 + mass a t β d x)

/-- The soft weights of the halfspace violations sum to at most one. The
remaining weight goes to a constant baseline score. -/
noncomputable def inside (x : Fin n → ℝ) : ℝ := 1 - ∑ j, weight a t β d j x

private lemma mass_nonneg (x : Fin n → ℝ) : 0 ≤ mass a t β d x :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

private lemma denom_pos (x : Fin n → ℝ) : 0 < 1 + mass a t β d x := by
  linarith [mass_nonneg a t β d x]

/-- Each soft constraint weight is nonnegative. -/
lemma weight_nonneg (j : ι) (x : Fin n → ℝ) :
    0 ≤ weight a t β d j x :=
  div_nonneg (Real.exp_pos _).le (denom_pos a t β d x).le

private lemma sum_weight_eq (x : Fin n → ℝ) :
    ∑ j, weight a t β d j x = mass a t β d x / (1 + mass a t β d x) := by
  simp only [weight, Finset.sum_div, mass]

private lemma inside_eq_reciprocal (x : Fin n → ℝ) :
    inside a t β d x = (1 + mass a t β d x)⁻¹ := by
  rw [inside, sum_weight_eq]
  field_simp [(denom_pos a t β d x).ne']
  ring

/-- A constraint's weight is its exponential divided by one plus the sum
of all the exponentiated violations. -/
lemma weight_eq (j : ι) (x : Fin n → ℝ) :
    weight a t β d j x = Real.exp (β * (linearForm a j x - t j) - d) /
      (1 + ∑ k, Real.exp (β * (linearForm a k x - t k) - d)) := rfl

/-- The soft indicator is the reciprocal of one plus the sum of the
exponentiated affine scores. -/
lemma inside_eq (x : Fin n → ℝ) :
    inside a t β d x =
      (1 + ∑ j, Real.exp (β * ((∑ i, a j i * x i) - t j) - d))⁻¹ := by
  rw [inside_eq_reciprocal]
  simp only [mass, score, linearForm_eq]

/-- The soft indicator takes values in the closed unit interval. -/
lemma inside_mem_Icc (x : Fin n → ℝ) : inside a t β d x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rw [inside_eq_reciprocal]
    positivity [denom_pos a t β d x]
  · exact sub_le_self _ (Finset.sum_nonneg fun j _ => weight_nonneg a t β d j x)

/-- The weighted sum of the constraint linear forms. -/
noncomputable def meanForm (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j, weight a t β d j x • linearForm a j

/-- Evaluate the weighted normal as a weighted sum of constraint scores. -/
lemma meanForm_eq (x y : Fin n → ℝ) :
    meanForm a t β d x y = ∑ j, weight a t β d j x * linearForm a j y := by
  simp [meanForm]

private lemma meanForm_single (x : Fin n → ℝ) (i : Fin n) :
    meanForm a t β d x (Pi.single i 1) = ∑ j, weight a t β d j x * a j i := by
  simp only [meanForm_eq, linearForm_single]

/-- The differential of the soft approximation to membership in the polytope. -/
noncomputable def differential (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  (-β * inside a t β d x) • meanForm a t β d x

/-- In a direction y the soft indicator differential is minus β times the
indicator times the average of the directional constraint scores, with weights
given by the baseline-normalized exponentials. -/
lemma differential_eq (x y : Fin n → ℝ) :
    differential a t β d x y = (-β * (inside a t β d x)^2) *
      ∑ j, Real.exp (β * ((∑ i, a j i * x i) - t j) - d) * (∑ i, a j i * y i) := by
  simp only [differential, ContinuousLinearMap.smul_apply, smul_eq_mul, meanForm_eq,
    weight, score, linearForm_eq, div_eq_mul_inv, ← inside_eq_reciprocal]
  simp only [mul_assoc, mul_left_comm (Real.exp _) (inside a t β d x), ← Finset.mul_sum]
  ring

omit [Fintype ι] in
private lemma hasFDerivAt_score (j : ι) (x : Fin n → ℝ) :
    HasFDerivAt (score a t β d j) ((β * score a t β d j x) • linearForm a j) x := by
  simpa [score, smul_smul, mul_comm] using
    ((((linearForm a j).hasFDerivAt.sub_const (t j)).const_smul β).sub_const d).exp

private lemma hasFDerivAt_mass (x : Fin n → ℝ) :
    HasFDerivAt (mass a t β d)
      (∑ j, (β * score a t β d j x) • linearForm a j) x := by
  exact HasFDerivAt.fun_sum fun j _ => hasFDerivAt_score a t β d j x

private lemma mass_differential_eq (x : Fin n → ℝ) :
    ∑ j, (β * score a t β d j x) • linearForm a j =
      (β * (1 + mass a t β d x)) • meanForm a t β d x := by
  rw [meanForm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, weight]
  congr 1
  field_simp [(denom_pos a t β d x).ne']

private lemma hasFDerivAt_reciprocal (x : Fin n → ℝ) :
    HasFDerivAt (fun z => (1 + mass a t β d z)⁻¹)
      ((-β / (1 + mass a t β d x)) • meanForm a t β d x) x := by
  have h := (hasFDerivAt_inv (denom_pos a t β d x).ne').comp x
    ((hasFDerivAt_mass a t β d x).const_add 1)
  convert h using 1
  ext y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
     ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
     mass_differential_eq]
  field_simp [(denom_pos a t β d x).ne']

omit [Fintype ι] in
private lemma continuous_score (j : ι) : Continuous (score a t β d j) :=
  (show Differentiable ℝ (score a t β d j) from
    fun x => (hasFDerivAt_score a t β d j x).differentiableAt).continuous

/-- Differentiate one weight by subtracting the weighted mean normal from its own normal. -/
lemma hasFDerivAt_weight (j : ι) (x : Fin n → ℝ) :
    HasFDerivAt (weight a t β d j) ((β * weight a t β d j x) •
      (linearForm a j - meanForm a t β d x)) x := by
  have h := (hasFDerivAt_score a t β d j x).mul (hasFDerivAt_reciprocal a t β d x)
  convert h using 1
  ext y
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, smul_eq_mul, weight]
  ring

/-- The soft indicator has the stated differential at every point. -/
lemma hasFDerivAt_inside (x : Fin n → ℝ) :
    HasFDerivAt (inside a t β d) (differential a t β d x) x := by
  rw [show inside a t β d = fun z => (1 + mass a t β d z)⁻¹ from
    funext (inside_eq_reciprocal a t β d), differential, inside_eq_reciprocal, ← div_eq_mul_inv]
  exact hasFDerivAt_reciprocal a t β d x

/-- The constraint weights are continuous. -/
lemma continuous_weight (j : ι) : Continuous (weight a t β d j) :=
  (show Differentiable ℝ (weight a t β d j) from
    fun x => (hasFDerivAt_weight a t β d j x).differentiableAt).continuous

/-- The differential of the soft indicator depends continuously on the input. -/
lemma continuous_differential : Continuous (differential a t β d) := by
  apply Continuous.smul
  · exact continuous_const.mul ((show Differentiable ℝ (inside a t β d) from
      fun x => (hasFDerivAt_inside a t β d x).differentiableAt).continuous)
  · exact continuous_finset_sum _ fun j _ =>
      (continuous_weight a t β d j).smul continuous_const


variable (ha : ∀ j, ∑ i, a j i ^ 2 = 1)

private noncomputable def meanVector (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∑ j, weight a t β d j x • WithLp.toLp 2 (a j)

private lemma meanVector_apply (x : Fin n → ℝ) (i : Fin n) :
    meanVector a t β d x i = meanForm a t β d x (Pi.single i 1) := by
  simp only [meanVector, meanForm_single]
  change (WithLp.ofLp (∑ j, weight a t β d j x •
    (WithLp.toLp 2 (a j) : EuclideanSpace ℝ (Fin n)))) i = _
  rw [show WithLp.ofLp (∑ j, weight a t β d j x • WithLp.toLp 2 (a j)) =
    ∑ j, weight a t β d j x • a j by
      exact map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) _ _]
  simp

omit [Fintype ι] in
include ha in
private lemma normal_norm (j : ι) : ‖(WithLp.toLp 2 (a j) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs, ha j]

include ha in
private lemma meanVector_norm_le (x : Fin n → ℝ) :
    ‖meanVector a t β d x‖ ≤ 1 - inside a t β d x := by
  rw [meanVector, inside, sub_sub_cancel]
  apply (norm_sum_le _ _).trans_eq
  exact Finset.sum_congr rfl fun j _ => by
    rw [norm_smul, Real.norm_of_nonneg (weight_nonneg a t β d j x), normal_norm a ha, mul_one]

include ha in
/-- Each coordinate of the weighted unit normals has absolute value at most one. -/
lemma norm_coeff_le (x : Fin n → ℝ) (i : Fin n) :
    |meanForm a t β d x (Pi.single i 1)| ≤ 1 := by
  rw [← meanVector_apply]
  refine (PiLp.norm_apply_le (meanVector a t β d x) i).trans ?_
  linarith [(meanVector_norm_le a t β d ha x), (inside_mem_Icc a t β d x).1]

private lemma differential_norm (hβ : 0 ≤ β) (x : Fin n → ℝ) :
    Real.sqrt (∑ i, (differential a t β d x (Pi.single i 1)) ^ 2) =
      β * inside a t β d x * ‖meanVector a t β d x‖ := by
  rw [differential, EuclideanSpace.norm_eq]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, neg_mul,
    neg_sq, mul_pow, ← Finset.mul_sum, meanVector_apply, Real.norm_eq_abs, sq_abs]
  rw [← mul_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hβ (inside_mem_Icc a t β d x).1)]

private noncomputable def coordinateDerivative (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  β * ((∑ j, weight a t β d j x * (a j i)^2) -
    (meanForm a t β d x (Pi.single i 1)) ^ 2)

private lemma coordinateDerivative_eq (i : Fin n) (x : Fin n → ℝ) :
    HasDerivAt (fun s => meanForm a t β d (Function.update x i s) (Pi.single i 1))
      (coordinateDerivative a t β d i x) (x i) := by
  have h (y : Fin n → ℝ) := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (hasFDerivAt_weight a t β d j y).mul_const (a j i))
  have h' := (h (Function.update x i (x i))).comp_hasDerivAt (x i)
    (hasDerivAt_update x i (x i))
  simp only [Function.update_eq_self] at h'
  simp only [meanForm_single]
  convert h' using 1
  simp only [coordinateDerivative, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul,
    linearForm_single]
  rw [show ∑ j, a j i * (β * weight a t β d j x *
      (a j i - (meanForm a t β d x) (Pi.single i 1))) =
      ∑ j, β * (weight a t β d j x * (a j i)^2 -
        (meanForm a t β d x) (Pi.single i 1) * (weight a t β d j x * a j i)) by
    apply Finset.sum_congr rfl
    intro j _
    ring]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← meanForm_single]
  ring

include ha in
private lemma coordinateDerivative_sum (x : Fin n → ℝ) :
    ∑ i, coordinateDerivative a t β d i x =
      β * (1 - inside a t β d x - ‖meanVector a t β d x‖ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, inside, sub_sub_cancel]
  simp only [coordinateDerivative, Real.norm_eq_abs, sq_abs, meanVector_apply,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 2
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, ha]

include ha in
private lemma differential_norm_le_divergence (hβ : 0 ≤ β) (x : Fin n → ℝ) :
    Real.sqrt (∑ i, (differential a t β d x (Pi.single i 1)) ^ 2) ≤
      ∑ i, coordinateDerivative a t β d i x := by
  rw [differential_norm a t β d hβ, coordinateDerivative_sum a t β d ha, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hβ
  nlinarith [(meanVector_norm_le a t β d ha x),
    norm_nonneg (meanVector a t β d x),
    mul_nonneg (norm_nonneg (meanVector a t β d x))
      (sub_nonneg.mpr (meanVector_norm_le a t β d ha x)),
    (inside_mem_Icc a t β d x).1]


private lemma meanForm_as_dot (x y : Fin n → ℝ) :
    meanForm a t β d x y =
      ∑ i, meanForm a t β d x (Pi.single i 1) * y i := by
  calc
    _ = ∑ j, ∑ i, weight a t β d j x * a j i * y i := by
      simp only [meanForm_eq, linearForm_eq, Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [meanForm_single, Finset.sum_mul]

/-- The weighted normal depends continuously on the input. -/
lemma continuous_meanForm : Continuous (meanForm a t β d) := by
  exact continuous_finset_sum _ fun j _ =>
    (continuous_weight a t β d j).smul continuous_const

private lemma continuous_meanForm_eq (i : Fin n) :
    Continuous (fun x => meanForm a t β d x (Pi.single i 1)) :=
  (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
    (continuous_meanForm a t β d)

private lemma continuous_coordinateDerivative (i : Fin n) :
    Continuous (coordinateDerivative a t β d i) :=
  continuous_const.mul
    ((continuous_finset_sum _ fun j _ => (continuous_weight a t β d j).mul
      continuous_const).sub ((continuous_meanForm_eq a t β d i).pow 2))

local notation "γ" => (Measure.pi fun _ : Fin n => standardGaussianMeasure)

omit [Fintype ι] in
/-- A coefficient of a unit normal has absolute value at most one. -/
lemma abs_coord_le (j : ι) (i : Fin n) (hj : ∑ i, a j i ^ 2 = 1) :
    |a j i| ≤ 1 := by
  have h := Finset.single_le_sum (f := fun k => a j k ^ 2) (fun k _ => sq_nonneg (a j k))
    (Finset.mem_univ i)
  change a j i ^ 2 ≤ _ at h
  rw [hj, ← sq_abs] at h
  nlinarith [abs_nonneg (a j i)]

include ha in
private lemma integrable_coordinateDerivative (hβ : 0 ≤ β) (i : Fin n) :
    Integrable (coordinateDerivative a t β d i) γ := by
  letI : IsProbabilityMeasure standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    infer_instance
  refine (integrable_const (2 * β)).mono'
    (continuous_coordinateDerivative a t β d i).aestronglyMeasurable ?_
  filter_upwards with x
  have hsum : 0 ≤ ∑ j, weight a t β d j x * (a j i)^2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (weight_nonneg a t β d j x) (sq_nonneg _)
  have hsum' : ∑ j, weight a t β d j x * (a j i)^2 ≤ 1 := by
    calc
      _ ≤ ∑ j, weight a t β d j x := Finset.sum_le_sum fun j _ => by
        apply mul_le_of_le_one_right (weight_nonneg a t β d j x)
        nlinarith [abs_coord_le a j i (ha j), sq_abs (a j i), abs_nonneg (a j i)]
      _ ≤ 1 := by
        have h := (inside_mem_Icc a t β d x).1
        rw [inside] at h
        linarith
  have hm : (meanForm a t β d x (Pi.single i 1))^2 ≤ 1 := by
    nlinarith [norm_coeff_le a t β d ha x i,
      sq_abs (meanForm a t β d x (Pi.single i 1)),
      abs_nonneg (meanForm a t β d x (Pi.single i 1))]
  rw [coordinateDerivative, Real.norm_eq_abs, abs_mul, abs_of_nonneg hβ]
  apply mul_le_mul_of_nonneg_left _ hβ |>.trans (le_of_eq (mul_comm _ _))
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (meanForm a t β d x (Pi.single i 1))]

include ha in
private lemma integrable_meanForm_eq (i : Fin n) :
    Integrable (fun x => meanForm a t β d x (Pi.single i 1)) γ := by
  letI : IsProbabilityMeasure standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    infer_instance
  exact (integrable_const (1 : ℝ)).mono' (continuous_meanForm_eq a t β d i).aestronglyMeasurable
    (Eventually.of_forall (norm_coeff_le a t β d ha · i))

include ha in
private lemma integrable_dot_term (i : Fin n) :
    Integrable (fun x => x i * meanForm a t β d x (Pi.single i 1)) γ := by
  refine (integrable_gaussianLinearMap (ContinuousLinearMap.proj i)).mono
    (((continuous_apply i).mul (continuous_meanForm_eq a t β d i)).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_coeff_le a t β d ha x i)

include ha in
private lemma integral_divergence_eq_integral_dot (hβ : 0 ≤ β) :
    (∫ x, ∑ i, coordinateDerivative a t β d i x ∂γ) =
      ∫ x, meanForm a t β d x x ∂γ := by
  simp_rw [fun x => meanForm_as_dot a t β d x x,
    show ∀ x i, meanForm a t β d x (Pi.single i 1) * x i =
      x i * meanForm a t β d x (Pi.single i 1) from fun x i => mul_comm _ _]
  rw [integral_finset_sum _ (fun i _ => integrable_coordinateDerivative a t β d ha hβ i),
    integral_finset_sum _ (fun i _ => integrable_dot_term a t β d ha i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact integral_coordinate_derivative_gaussianPi i _ _
    (coordinateDerivative_eq a t β d i) (integrable_meanForm_eq a t β d ha i)
    (integrable_coordinateDerivative a t β d ha hβ i) (integrable_dot_term a t β d ha i)


include ha in
/-- Integrating the Euclidean gradient of the soft indicator costs at most
the Gaussian mean of the weighted normal dotted with the input.

**Proof sketch.** Bound the gradient by the divergence of the weighted normal,
then use Gaussian integration by parts. -/
lemma lintegral_gradient_le_integral_dot (hβ : 0 ≤ β) :
    (∫⁻ x, ENNReal.ofReal
      (Real.sqrt (∑ i, (differential a t β d x (Pi.single i 1)) ^ 2)) ∂γ) ≤
      ENNReal.ofReal (∫ x, meanForm a t β d x x ∂γ) := by
  have hi : Integrable (fun x => ∑ i, coordinateDerivative a t β d i x) γ :=
    integrable_finset_sum _ fun i _ => integrable_coordinateDerivative a t β d ha hβ i
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (∑ i, coordinateDerivative a t β d i x) ∂γ :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal
        (differential_norm_le_divergence a t β d ha hβ x)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun x => (Real.sqrt_nonneg _).trans
          (differential_norm_le_divergence a t β d ha hβ x)),
        integral_divergence_eq_integral_dot a t β d ha hβ]

include ha in
/-- The weighted normal dotted with the input is Gaussian integrable. -/
lemma integrable_meanForm_dot : Integrable (fun x => meanForm a t β d x x) γ := by
  simp_rw [fun x => meanForm_as_dot a t β d x x,
    show ∀ x i, meanForm a t β d x (Pi.single i 1) * x i =
      x i * meanForm a t β d x (Pi.single i 1) from fun x i => mul_comm _ _]
  exact integrable_finset_sum _ fun i _ => integrable_dot_term a t β d ha i

private lemma scale_tendsto : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

/-- The soft indicators converge pointwise to the closed intersection of the
given halfspaces. The negative linear term in the exponent forces convergence
to one at boundary points, while a violated constraint grows quadratically. -/
lemma tendsto_inside (x : Fin n → ℝ) :
    Tendsto (fun k : ℕ => inside a t ((k + 1 : ℝ)^2) (k + 1) x) atTop
      (𝓝 ({y : Fin n → ℝ | ∀ j, ∑ i, a j i * y i ≤ t j}.indicator (fun _ => (1 : ℝ)) x)) := by
  classical
  simp only [Set.indicator_apply, Set.mem_setOf_eq, ← linearForm_eq]
  simp only [inside_eq_reciprocal]
  by_cases hx : ∀ j, linearForm a j x ≤ t j
  · rw [if_pos hx]
    have hm : Tendsto (fun k : ℕ => mass a t ((k + 1 : ℝ)^2) (k + 1) x) atTop (𝓝 0) := by
      have he : Tendsto (fun k : ℕ => (Fintype.card ι : ℝ) * Real.exp (-((k : ℝ)+1)))
          atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp scale_tendsto)).const_mul
          (Fintype.card ι : ℝ)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      · intro k
        exact mass_nonneg a t _ _ x
      · intro k
        calc
          _ ≤ ∑ _j : ι, Real.exp (-((k : ℝ)+1)) := Finset.sum_le_sum fun j _ =>
            Real.exp_le_exp.mpr (by
              linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ((k : ℝ)+1))
                (sub_nonpos.mpr (hx j))])
          _ = _ := by simp
    simpa using (hm.const_add 1).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
  · rw [if_neg hx]
    push_neg at hx
    obtain ⟨j, hj⟩ := hx
    let u : ℝ := linearForm a j x - t j
    have hu : 0 < u := sub_pos.mpr hj
    have hes : Tendsto (fun k : ℕ => ((k + 1 : ℝ)^2) * u - (k + 1)) atTop atTop := by
      apply tendsto_atTop_mono' atTop ?_ scale_tendsto
      filter_upwards [(tendsto_atTop.1 scale_tendsto) (2/u)] with k hk
      have hk' : 2 ≤ ((k : ℝ)+1) * u := (div_le_iff₀ hu).1 hk
      have hk'' := mul_le_mul_of_nonneg_left hk' (show 0 ≤ (k : ℝ) + 1 by positivity)
      nlinarith
    have hm : Tendsto (fun k : ℕ => 1 + mass a t ((k + 1 : ℝ)^2) (k + 1) x) atTop atTop := by
      apply tendsto_atTop_mono (f := fun k : ℕ => Real.exp (((k + 1 : ℝ)^2)*u - (k+1))) ?_
        (Real.tendsto_exp_atTop.comp hes)
      intro k
      calc
        _ ≤ mass a t ((k + 1 : ℝ)^2) (k + 1) x :=
          Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j)
        _ ≤ _ := le_add_of_nonneg_left zero_le_one
    exact tendsto_inv_atTop_zero.comp hm

/-- The soft indicator is strictly positive. -/
lemma inside_pos (x : Fin n → ℝ) : 0 < inside a t β d x := by
  rw [inside_eq_reciprocal]
  exact inv_pos.mpr (denom_pos a t β d x)

/-- Each weight is at most the complement of the soft indicator. -/
lemma weight_le_complement (j : ι) (x : Fin n → ℝ) :
    weight a t β d j x ≤ 1 - inside a t β d x := by
  rw [inside, sub_sub_cancel]
  exact Finset.single_le_sum (fun j _ => weight_nonneg a t β d j x) (Finset.mem_univ j)

/-- Each constraint weight is at most one. -/
lemma weight_le_one (j : ι) (x : Fin n → ℝ) : weight a t β d j x ≤ 1 :=
  (weight_le_complement a t β d j x).trans (sub_le_self _ (inside_pos a t β d x).le)

/-- The soft indicator is continuous. -/
lemma continuous_inside : Continuous (inside a t β d) :=
  (show Differentiable ℝ _ from
    fun x => (hasFDerivAt_inside a t β d x).differentiableAt).continuous

/-- Taking logarithms of a constraint weight separates its score and normalization. -/
lemma log_weight_eq (j : ι) (x : Fin n → ℝ) :
    Real.log (weight a t β d j x) =
      β * (linearForm a j x - t j) - d + Real.log (inside a t β d x) := by
  rw [weight, score, Real.log_div (Real.exp_pos _).ne' (denom_pos a t β d x).ne',
    Real.log_exp, inside_eq_reciprocal, Real.log_inv, sub_eq_add_neg]

/-- Each soft constraint weight is strictly positive. -/
lemma weight_pos (j : ι) (x : Fin n → ℝ) : 0 < weight a t β d j x :=
  div_pos (Real.exp_pos _) (denom_pos a t β d x)

/-- The soft indicator is one minus the total constraint weight. -/
lemma inside_eq_sub_sum_weights (x : Fin n → ℝ) :
    inside a t β d x = 1 - ∑ j, weight a t β d j x := rfl

/-- The differential is a scalar multiple of the weighted normal. -/
lemma differential_eq_meanForm (x : Fin n → ℝ) :
    differential a t β d x = (-β * inside a t β d x) • meanForm a t β d x := rfl

include ha in
/-- The Euclidean gradient length is bounded by the total weight times
the common derivative factor. -/
lemma differential_norm_le_weightSum (hβ : 0 ≤ β) (x : Fin n → ℝ) :
    Real.sqrt (∑ i, (differential a t β d x (Pi.single i 1)) ^ 2) ≤
      ∑ j, β * inside a t β d x * weight a t β d j x := by
  rw [differential_norm a t β d hβ, ← Finset.mul_sum,
    ← sub_sub_cancel (a := (1 : ℝ)) (∑ j, weight a t β d j x), ← inside]
  exact mul_le_mul_of_nonneg_left (meanVector_norm_le a t β d ha x)
    (mul_nonneg hβ (inside_pos a t β d x).le)

include ha in
/-- The Euclidean gradient length of the soft indicator is bounded by its scale. -/
lemma differential_norm_le_scale (hβ : 0 ≤ β) (x : Fin n → ℝ) :
    Real.sqrt (∑ i, (differential a t β d x (Pi.single i 1)) ^ 2) ≤ β := by
  refine (differential_norm_le_weightSum a t β d ha hβ x).trans ?_
  rw [← Finset.mul_sum, ← sub_sub_cancel (a := (1 : ℝ)) (∑ j, weight a t β d j x), ← inside]
  exact (mul_le_of_le_one_right (mul_nonneg hβ (inside_pos a t β d x).le)
    (sub_le_self _ (inside_pos a t β d x).le)).trans
    (mul_le_of_le_one_right hβ (inside_mem_Icc a t β d x).2)

include ha in
/-- Each coordinate derivative of the soft indicator is bounded by its scale. -/
lemma abs_differential_coord_le (hβ : 0 ≤ β) (x : Fin n → ℝ) (i : Fin n) :
    ‖differential a t β d x (Pi.single i 1)‖ ≤ β := by
  simp only [differential, ContinuousLinearMap.smul_apply, smul_eq_mul, Real.norm_eq_abs,
    abs_mul, abs_neg, abs_of_nonneg hβ, abs_of_nonneg (inside_pos a t β d x).le]
  exact (mul_le_of_le_one_right (mul_nonneg hβ (inside_pos a t β d x).le)
    (norm_coeff_le a t β d ha x i)).trans
    (mul_le_of_le_one_right hβ (inside_mem_Icc a t β d x).2)

include ha in
/-- The radial derivative of the soft indicator is Gaussian integrable. -/
lemma integrable_neg_radial_derivative (hβ : 0 < β) :
    Integrable (fun x => -(differential a t β d x x)) γ := by
  apply ((integrable_meanForm_dot a t β d ha).const_mul β).mono
    (((continuous_differential a t β d).clm_apply continuous_id).neg.aestronglyMeasurable)
  filter_upwards [] with x
  simp only [differential, ContinuousLinearMap.smul_apply, smul_eq_mul, neg_mul, neg_neg,
    Real.norm_eq_abs, abs_mul, abs_of_pos hβ, abs_of_nonneg (inside_pos a t β d x).le]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hβ.le (inside_mem_Icc a t β d x).2) (abs_nonneg _)

end PolytopeSoftmax
end BooleanAnalysis.GaussianSpace
