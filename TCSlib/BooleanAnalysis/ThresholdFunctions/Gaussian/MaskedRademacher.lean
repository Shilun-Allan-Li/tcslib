/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.Hypercontractivity.Cube.General.Kernel
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.Rademacher

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Masked Rademacher sums and Boolean noise

## Main definitions

* `maskFlip`: flip the coordinates selected by a Boolean mask.
* `noiseMaskWeight`: the product weight of a coordinate-flip mask.
* `maskedRademacherSum`: a weighted sign sum over one mask class.

## Main results

Noise stability is the weighted average over coordinate-flip masks. For a
fixed mask, its retained and flipped weighted sums are independent, centered,
and have second moments given by their respective squared coefficient masses.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §2.4 and §5.2.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace BooleanAnalysis.ThresholdFunctions




/-- Flip precisely the coordinates selected by the Boolean mask. -/
def maskFlip {n : ℕ} (mask x : BoolCube n) : BoolCube n :=
  fun i ↦ Bool.xor (x i) (mask i)
/-- The mask flip is coordinatewise Boolean exclusive-or. -/
lemma maskFlip_apply {n : ℕ} (mask x : BoolCube n) (i : Fin n) :
    maskFlip mask x i = Bool.xor (x i) (mask i) := rfl
/-- For fixed input, exclusive-or is an involution on masks. -/
lemma maskFlip_involutive_right {n : ℕ} (x : BoolCube n) :
    Function.Involutive (fun mask ↦ maskFlip mask x) := by
  intro mask
  funext i
  change maskFlip (maskFlip mask x) x i = mask i
  rw [maskFlip_apply, maskFlip_apply]
  cases x i <;> cases mask i <;> rfl
/-- A selected flip negates the corresponding coordinate sign. -/
lemma boolToSign_maskFlip {n : ℕ} (mask x : BoolCube n) (i : Fin n) :
    boolToSign (maskFlip mask x i) =
      if mask i then -boolToSign (x i) else boolToSign (x i) := by
  rw [maskFlip_apply]
  cases x i <;> cases mask i <;> norm_num [boolToSign_false, boolToSign_true]
/-- The product weight of a mask whose coordinates flip with probability `(1-ρ)/2`. [OD14, §2.4] -/
noncomputable def noiseMaskWeight {n : ℕ} (ρ : ℝ) (mask : BoolCube n) : ℝ :=
  ∏ i, if mask i then (1 - ρ) / 2 else (1 + ρ) / 2
/-- The noise mask weight is the product of its one-coordinate flip or retention weights. -/
lemma noiseMaskWeight_eq {n : ℕ} (ρ : ℝ) (mask : BoolCube n) :
    noiseMaskWeight ρ mask = ∏ i, if mask i then (1 - ρ) / 2 else (1 + ρ) / 2 := rfl
/-- Every noise mask weight is nonnegative when the correlation lies in `[-1,1]`. -/
lemma noiseMaskWeight_nonneg {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (mask : BoolCube n) : 0 ≤ noiseMaskWeight ρ mask := by
  rw [noiseMaskWeight_eq]
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith [hρ.1, hρ.2]
/-- The mask weights sum to one for every real correlation parameter. [OD14, §2.4]

**Proof sketch.** Factor the sum over masks into a product of two-point sums, each equal to one. -/
lemma sum_noiseMaskWeight {n : ℕ} (ρ : ℝ) :
    ∑ mask : BoolCube n, noiseMaskWeight ρ mask = 1 := by
  simp_rw [noiseMaskWeight_eq]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) ↦
    if b then (1 - ρ) / 2 else (1 + ρ) / 2)]
  have he : (∑ b : Bool, if b then (1 - ρ) / 2 else (1 + ρ) / 2) = 1 := by
    norm_num only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]
    ring
  simp only [he, Finset.prod_const_one]
/-- The noise kernel is its defining coordinate product. -/
private lemma noiseKernel_eq_product {n : ℕ} (ρ : ℝ) (x y : BoolCube n) :
    Hypercontractivity.noiseKernel ρ x y =
      ∏ i : Fin n, (1 + ρ * boolToSign (x i) * boolToSign (y i)) / 2 := rfl
/-- The transition kernel of a masked flip equals the mask's product weight. [OD14, §2.4] -/
lemma noiseKernel_maskFlip {n : ℕ} (ρ : ℝ) (mask x : BoolCube n) :
    Hypercontractivity.noiseKernel ρ x (maskFlip mask x) = noiseMaskWeight ρ mask := by
  rw [noiseKernel_eq_product, noiseMaskWeight_eq]
  apply Finset.prod_congr rfl
  intro i _
  rw [boolToSign_maskFlip]
  cases mask i <;> cases x i <;>
    norm_num [boolToSign_false, boolToSign_true] <;> ring
/-- The noise operator is the weighted sum over independent coordinate-flip masks. [OD14, §2.4]

**Proof sketch.** Reindex the kernel sum by the exclusive-or bijection between output words and flip masks. -/
lemma noiseOp_eq_sum_maskFlip {n : ℕ} (ρ : ℝ) (f : BooleanFunc n) (x : BoolCube n) :
    noiseOp ρ f x = ∑ mask : BoolCube n, noiseMaskWeight ρ mask * f (maskFlip mask x) := by
  rw [Hypercontractivity.noiseOp_eq_kernel_sum]
  let e : BoolCube n ≃ BoolCube n :=
    { toFun := fun mask ↦ maskFlip mask x
      invFun := fun mask ↦ maskFlip mask x
      left_inv := maskFlip_involutive_right x
      right_inv := maskFlip_involutive_right x }
  rw [← e.sum_comp (fun y ↦ Hypercontractivity.noiseKernel ρ x y * f y)]
  apply Finset.sum_congr rfl
  intro mask _
  change Hypercontractivity.noiseKernel ρ x (maskFlip mask x) * f (maskFlip mask x) = _
  rw [noiseKernel_maskFlip]
/-- Cube expectation equals its uniform weighted finite sum. -/
private lemma expect_eq_weighted_sum {n : ℕ} (f : BooleanFunc n) :
    expect f = uniformWeight n * ∑ x : BoolCube n, f x := rfl
/-- Noise stability is the mask-weighted expectation of the original and flipped function values. This algebraic identity holds for every real correlation. [OD14, §2.4]

**Proof sketch.** Expand the noise operator as a mask sum, then exchange the finite mask and cube sums. -/
lemma noiseStability_eq_sum_maskFlip {n : ℕ} (ρ : ℝ) (f : BooleanFunc n) :
    noiseStability ρ f = ∑ mask : BoolCube n, noiseMaskWeight ρ mask *
      expect (fun x ↦ f x * f (maskFlip mask x)) := by
  rw [noiseStability_eq, innerProduct_eq, expect_eq_weighted_sum]
  simp_rw [noiseOp_eq_sum_maskFlip, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro mask _
  rw [expect_eq_weighted_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The weighted Rademacher sum restricted to the coordinates where a mask equals a prescribed Boolean value. -/
noncomputable def maskedRademacherSum {n : ℕ} (a : Fin n → ℝ) (mask : BoolCube n)
    (b : Bool) (x : BoolCube n) : ℝ :=
  ∑ i, (if mask i = b then a i else 0) * boolToSign (x i)
/-- A masked Rademacher sum uses the original coefficient on selected coordinates and zero on the others. -/
lemma maskedRademacherSum_eq {n : ℕ} (a : Fin n → ℝ) (mask : BoolCube n)
    (b : Bool) (x : BoolCube n) :
    maskedRademacherSum a mask b x =
      ∑ i, (if mask i = b then a i else 0) * boolToSign (x i) := rfl
/-- A masked Rademacher sum is the sum over the filtered set of selected coordinates. -/
lemma maskedRademacherSum_eq_sum_filter {n : ℕ} (a : Fin n → ℝ) (mask : BoolCube n)
    (b : Bool) (x : BoolCube n) :
    maskedRademacherSum a mask b x =
      ∑ i ∈ Finset.univ.filter (fun i ↦ mask i = b), a i * boolToSign (x i) := by
  rw [maskedRademacherSum_eq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp
/-- A masked Rademacher sum is measurable. -/
lemma measurable_maskedRademacherSum {n : ℕ} (a : Fin n → ℝ) (mask : BoolCube n)
    (b : Bool) : Measurable (maskedRademacherSum a mask b) := by
  simp_rw [show maskedRademacherSum a mask b =
    (fun x ↦ ∑ i, (if mask i = b then a i else 0) * boolToSign (x i)) from rfl]
  exact Finset.measurable_sum _ (fun i _ ↦
    measurable_weighted_uniformBoolCoordinate (if mask i = b then a i else 0) i)
/-- A masked Rademacher sum belongs to every integrability class under the uniform Boolean product law. -/
lemma memLp_maskedRademacherSum {n : ℕ} (a : Fin n → ℝ) (mask : BoolCube n)
    (b : Bool) (p : ℝ≥0∞) :
    MemLp (maskedRademacherSum a mask b) p
      (Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure) := by
  exact memLp_finset_sum _ (fun i _ ↦
    memLp_weighted_uniformBoolCoordinate (if mask i = b then a i else 0) i p)
/-- A masked Rademacher sum has mean zero. [OD14, §5.2] -/
lemma integral_maskedRademacherSum {n : ℕ} (a : Fin n → ℝ) (mask : BoolCube n)
    (b : Bool) :
    (∫ x, maskedRademacherSum a mask b x
      ∂(Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)) = 0 := by
  simp_rw [maskedRademacherSum_eq]
  rw [integral_finset_sum _ (fun i _ ↦
    (memLp_weighted_uniformBoolCoordinate (if mask i = b then a i else 0) i 2).integrable
      (by norm_num))]
  simp only [integral_weighted_uniformBoolCoordinate, Finset.sum_const_zero]
/-- The second moment of a masked Rademacher sum is the squared coefficient mass of its selected coordinates. [OD14, §5.2]

**Proof sketch.** Independence and centering eliminate cross terms; each coordinate contributes its squared coefficient. -/
lemma integral_sq_maskedRademacherSum {n : ℕ} (a : Fin n → ℝ) (mask : BoolCube n)
    (b : Bool) :
    (∫ x, maskedRademacherSum a mask b x ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure)) =
      ∑ i, if mask i = b then a i ^ 2 else 0 := by
  simp_rw [maskedRademacherSum_eq]
  rw [integral_sq_sum_of_independent_centered _
    (fun i (x : BoolCube n) ↦ (if mask i = b then a i else 0) * boolToSign (x i))
    (fun i ↦ measurable_weighted_uniformBoolCoordinate _ i)
    (fun i ↦ memLp_weighted_uniformBoolCoordinate _ i 2)
    (iIndepFun_weighted_uniformBoolCoordinate _)
    (fun i ↦ integral_weighted_uniformBoolCoordinate _ i)]
  simp only [integral_sq_weighted_uniformBoolCoordinate, ite_pow,
    zero_pow (by decide : (2 : ℕ) ≠ 0)]
/-- The two sums selected by the complementary mask values are independent. [OD14, §5.2]

**Proof sketch.** Their coordinate sets are disjoint. Independence of coordinate subfamilies is preserved under taking their measurable sums. -/
lemma indepFun_maskedRademacherSum {n : ℕ} (a : Fin n → ℝ) (mask : BoolCube n) :
    IndepFun (maskedRademacherSum a mask false) (maskedRademacherSum a mask true)
      (Measure.pi fun _ : Fin n ↦ (PMF.uniformOfFintype Bool).toMeasure) := by
  classical
  let S := Finset.univ.filter (fun i ↦ mask i = false)
  let T := Finset.univ.filter (fun i ↦ mask i = true)
  have hd : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hif := Finset.mem_filter.mp hi |>.2
    have hit := Finset.mem_filter.mp hj |>.2
    exact Bool.false_ne_true (hif.symm.trans hit)
  have h := (iIndepFun_weighted_uniformBoolCoordinate a).indepFun_finset S T hd
    (fun i ↦ measurable_weighted_uniformBoolCoordinate (a i) i)
  have hs : Measurable (fun z : S → ℝ ↦ ∑ i, z i) :=
    Finset.measurable_sum _ (fun i _ ↦ measurable_pi_apply i)
  have ht : Measurable (fun z : T → ℝ ↦ ∑ i, z i) :=
    Finset.measurable_sum _ (fun i _ ↦ measurable_pi_apply i)
  have h' := h.comp hs ht
  have he (b : Bool) (x : BoolCube n) :
      (∑ i : Finset.univ.filter (fun i ↦ mask i = b), a i * boolToSign (x i)) =
      maskedRademacherSum a mask b x := by
    rw [Finset.sum_coe_sort (Finset.univ.filter (fun i ↦ mask i = b))
      (fun i ↦ a i * boolToSign (x i)), maskedRademacherSum_eq_sum_filter]
  convert h' using 1 <;> funext x <;> exact (he _ x).symm
/-- Adding the two complementary masked sums recovers the original weighted Rademacher sum. -/
lemma maskedRademacherSum_add {n : ℕ} (a : Fin n → ℝ) (mask x : BoolCube n) :
    maskedRademacherSum a mask false x + maskedRademacherSum a mask true x =
      ∑ i, a i * boolToSign (x i) := by
  rw [maskedRademacherSum_eq, maskedRademacherSum_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases mask i <;> simp
/-- Subtracting the selected-flip sum from the retained sum gives the weighted sum evaluated on the flipped cube point. -/
lemma maskedRademacherSum_sub {n : ℕ} (a : Fin n → ℝ) (mask x : BoolCube n) :
    maskedRademacherSum a mask false x - maskedRademacherSum a mask true x =
      ∑ i, a i * boolToSign (maskFlip mask x i) := by
  rw [maskedRademacherSum_eq, maskedRademacherSum_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [boolToSign_maskFlip]
  cases mask i <;> simp

end BooleanAnalysis.ThresholdFunctions

