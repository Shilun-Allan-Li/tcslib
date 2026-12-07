/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.GaussianBasics
import Mathlib.Probability.Distributions.Gaussian.Fernique
set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false
/-!
# Gaussian probabilities of scaled absolute-value windows

## Main definitions

This file introduces no definitions.

## Main results

* `measurePreserving_standardGaussianSqrtMix`: the orthogonal mixing with
  coefficients `sqrt p` and `sqrt (1-p)` preserves the planar standard Gaussian.
* `gaussian_scaled_abs_window`: the probability of
  `|sqrt (1-p) Z₂| ≤ |sqrt p Z₁|` equals
  `1/2 + arcsin (2p-1) / π`, including the endpoints `p=0,1`.

The proof reuses Gaussian rotation invariance and Sheppard's formula.
It supplies the fixed-variance Gaussian comparison in the selector
decomposition of regular threshold functions.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*,
  Cambridge University Press, 2014, §5.2 (Sheppard's formula).
* [She99] W. F. Sheppard, On the application of the theory of error to cases of
  normal distribution and normal correlation, 1899.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BooleanAnalysis.ThresholdFunctions
/-- A planar rotation preserves the product of two standard Gaussian laws.
[OD14, §5.2], a specialization of Mathlib's centered Gaussian rotation invariance. -/
lemma measurePreserving_standardGaussianRotation (t : ℝ) :
    MeasurePreserving (ContinuousLinearMap.rotation t : ℝ × ℝ →L[ℝ] ℝ × ℝ)
      (standardGaussianMeasure.prod standardGaussianMeasure)
      (standardGaussianMeasure.prod standardGaussianMeasure) := by
  letI : IsProbabilityMeasure standardGaussianMeasure :=
    inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
  letI : IsGaussian standardGaussianMeasure :=
    inferInstanceAs (IsGaussian (gaussianReal 0 1))
  refine ⟨(ContinuousLinearMap.rotation t).continuous.measurable, ?_⟩
  apply IsGaussian.map_rotation_eq_self
  change (∫ x : ℝ, x ∂gaussianReal 0 1) = 0
  exact integral_id_gaussianReal

/-- The orthogonal map `(x,y) ↦ (sqrt p*x - sqrt(1-p)*y,
sqrt(1-p)*x + sqrt p*y)` preserves the planar standard Gaussian when `0 ≤ p ≤ 1`.
[OD14, §5.2]

**Proof sketch.** Choose the angle with cosine `sqrt p`. Its sine is
`sqrt (1-p)`, so the map is rotation through the negative of this angle. -/
lemma measurePreserving_standardGaussianSqrtMix {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    MeasurePreserving
      (fun z : ℝ × ℝ => (Real.sqrt p*z.1-Real.sqrt (1-p)*z.2,
        Real.sqrt (1-p)*z.1+Real.sqrt p*z.2))
      (standardGaussianMeasure.prod standardGaussianMeasure)
      (standardGaussianMeasure.prod standardGaussianMeasure) := by
  let θ := Real.arccos (Real.sqrt p)
  have hcos : Real.cos θ = Real.sqrt p :=
    Real.cos_arccos (by linarith [Real.sqrt_nonneg p]) ((Real.sqrt_le_one).mpr hp.2)
  have hsin : Real.sin θ = Real.sqrt (1-p) := by
    rw [Real.sin_arccos, Real.sq_sqrt hp.1]
  have hrot : (ContinuousLinearMap.rotation (-θ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) =
      (fun z : ℝ × ℝ => (Real.sqrt p*z.1-Real.sqrt (1-p)*z.2,
        Real.sqrt (1-p)*z.1+Real.sqrt p*z.2)) := by
    funext z
    ext <;> simp only [ContinuousLinearMap.rotation_apply, Real.cos_neg, Real.sin_neg,
      hcos, hsin, smul_eq_mul] <;> ring
  rw [← hrot]
  exact measurePreserving_standardGaussianRotation (-θ)

/-- The negative quadrant of `sqrt p*Z₁ ± sqrt(1-p)*Z₂` has the
correlated Gaussian quadrant probability with correlation `2p-1`.
[OD14, §5.2]

**Proof sketch.** Rotate so the difference is the first standard coordinate.
The sum becomes `(2p-1)` times that coordinate plus
`sqrt(1-(2p-1)²)` times the second coordinate. Rotation invariance identifies
the event with the existing correlated Gaussian quadrant. -/
lemma gaussian_scaled_negative_quadrant_eq {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    ((standardGaussianMeasure.prod standardGaussianMeasure)
      {z | Real.sqrt p * z.1 + Real.sqrt (1-p) * z.2 ≤ 0 ∧
        Real.sqrt p * z.1 - Real.sqrt (1-p) * z.2 ≤ 0}).toReal =
      gaussianQuadrantProbability (2*p-1) := by
  let r := 2*p-1
  have hsp : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp.1
  have hsq : (Real.sqrt (1-p)) ^ 2 = 1-p := Real.sq_sqrt (by linarith [hp.2])
  have hr : 0 ≤ 1-r^2 := by dsimp only [r]; nlinarith [hp.1,hp.2]
  have hroot : Real.sqrt (1-r^2) = 2 * Real.sqrt p * Real.sqrt (1-p) := by
    apply (Real.sqrt_eq_iff_eq_sq hr (by positivity)).mpr
    nlinarith [sq_nonneg (Real.sqrt p * Real.sqrt (1-p))]
  have hQ : MeasurableSet {z : ℝ × ℝ | z.1 ≤ 0 ∧
      r*z.1 + Real.sqrt (1-r^2)*z.2 ≤ 0} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le ((measurable_fst.const_mul r).add
        (measurable_snd.const_mul _)) measurable_const)
  have he : (fun z : ℝ × ℝ => (Real.sqrt p*z.1-Real.sqrt (1-p)*z.2,
      Real.sqrt (1-p)*z.1+Real.sqrt p*z.2)) ⁻¹'
      {z | z.1 ≤ 0 ∧ r*z.1+Real.sqrt (1-r^2)*z.2 ≤ 0} =
      {z | Real.sqrt p*z.1+Real.sqrt (1-p)*z.2 ≤ 0 ∧
        Real.sqrt p*z.1-Real.sqrt (1-p)*z.2 ≤ 0} := by
    ext z
    simp only [mem_preimage, mem_setOf_eq]
    have hlin : r*(Real.sqrt p*z.1-Real.sqrt (1-p)*z.2) +
        Real.sqrt (1-r^2)*(Real.sqrt (1-p)*z.1+Real.sqrt p*z.2) =
          Real.sqrt p*z.1+Real.sqrt (1-p)*z.2 := by
      rw [hroot]
      dsimp only [r]
      calc
        _ = Real.sqrt p*z.1*(2*(p+(Real.sqrt (1-p))^2)-1) +
            Real.sqrt (1-p)*z.2*(2*((Real.sqrt p)^2-p)+1) := by ring
        _ = _ := by rw [hsp,hsq]; ring
    rw [hlin]
    exact and_comm
  rw [gaussianQuadrantProbability_eq]
  have h := (measurePreserving_standardGaussianSqrtMix hp).measureReal_preimage hQ.nullMeasurableSet
  rw [he] at h
  exact h

/-- The Gaussian scaled absolute-value window has twice the negative-quadrant
probability with correlation `2p-1`, for every `0 ≤ p ≤ 1`.
[OD14, §5.2]

**Proof sketch.** The window is the union of the positive and negative
quadrants for the sum and difference forms. Half-turn invariance makes
their probabilities equal. Their intersection is null: it is contained in
the zero set of the difference, which becomes a standard Gaussian coordinate
under the orthogonal mixing. This also covers degenerate endpoint weights. -/
lemma gaussian_scaled_abs_window_eq_twice_quadrant {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    ((standardGaussianMeasure.prod standardGaussianMeasure)
      {z | |Real.sqrt (1-p)*z.2| ≤ |Real.sqrt p*z.1|}).toReal =
      2 * gaussianQuadrantProbability (2*p-1) := by
  letI : IsProbabilityMeasure standardGaussianMeasure :=
    inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
  letI : NoAtoms standardGaussianMeasure := noAtoms_gaussianReal (by norm_num)
  let γ := standardGaussianMeasure.prod standardGaussianMeasure
  letI : IsProbabilityMeasure γ := inferInstanceAs
    (IsProbabilityMeasure (standardGaussianMeasure.prod standardGaussianMeasure))
  let N : Set (ℝ × ℝ) := {z | Real.sqrt p*z.1+Real.sqrt (1-p)*z.2 ≤ 0 ∧
    Real.sqrt p*z.1-Real.sqrt (1-p)*z.2 ≤ 0}
  let P : Set (ℝ × ℝ) := {z | 0 ≤ Real.sqrt p*z.1+Real.sqrt (1-p)*z.2 ∧
    0 ≤ Real.sqrt p*z.1-Real.sqrt (1-p)*z.2}
  have hmL : Measurable (fun z : ℝ × ℝ => Real.sqrt p*z.1+Real.sqrt (1-p)*z.2) :=
    (measurable_fst.const_mul _).add (measurable_snd.const_mul _)
  have hmR : Measurable (fun z : ℝ × ℝ => Real.sqrt p*z.1-Real.sqrt (1-p)*z.2) :=
    (measurable_fst.const_mul _).sub (measurable_snd.const_mul _)
  have hN : MeasurableSet N :=
    (measurableSet_le hmL measurable_const).inter (measurableSet_le hmR measurable_const)
  have hP : MeasurableSet P :=
    (measurableSet_le measurable_const hmL).inter (measurableSet_le measurable_const hmR)
  have hNprob : γ.real N = gaussianQuadrantProbability (2*p-1) :=
    gaussian_scaled_negative_quadrant_eq hp
  have hPprob : γ.real P = γ.real N := by
    have he : (ContinuousLinearMap.rotation Real.pi : ℝ × ℝ →L[ℝ] ℝ × ℝ) ⁻¹' N = P := by
      ext z
      simp only [N, P, mem_preimage, mem_setOf_eq, ContinuousLinearMap.rotation_apply,
        Real.cos_pi, Real.sin_pi, smul_eq_mul, neg_one_mul, zero_mul, add_zero]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    have h := (measurePreserving_standardGaussianRotation Real.pi).measureReal_preimage hN.nullMeasurableSet
    rw [he] at h
    exact h
  have hZ : γ {z : ℝ × ℝ | z.1 = 0} = 0 := by
    have he : {z : ℝ × ℝ | z.1 = 0} = ({0} : Set ℝ) ×ˢ univ := by ext z; simp
    rw [he]
    change (standardGaussianMeasure.prod standardGaussianMeasure) (({0} : Set ℝ) ×ˢ univ) = 0
    rw [Measure.prod_prod]
    simp only [measure_singleton, zero_mul]
  have hRzero : γ {z : ℝ × ℝ | Real.sqrt p*z.1-Real.sqrt (1-p)*z.2 = 0} = 0 := by
    have hzeroMeas : MeasurableSet {z : ℝ × ℝ | z.1 = 0} :=
      measurableSet_eq_fun measurable_fst measurable_const
    have h := (measurePreserving_standardGaussianSqrtMix hp).measure_preimage hzeroMeas.nullMeasurableSet
    change γ {z : ℝ × ℝ | Real.sqrt p*z.1-Real.sqrt (1-p)*z.2 = 0} =
      γ {z : ℝ × ℝ | z.1 = 0} at h
    exact h.trans hZ
  have hInter : γ (N ∩ P) = 0 := by
    apply measure_mono_null (t := {z : ℝ × ℝ | Real.sqrt p*z.1-Real.sqrt (1-p)*z.2 = 0}) ?_ hRzero
    intro z hz
    exact le_antisymm hz.1.2 hz.2.2
  have he : {z : ℝ × ℝ | |Real.sqrt (1-p)*z.2| ≤ |Real.sqrt p*z.1|} = N ∪ P := by
    ext z
    simp only [N, P, mem_setOf_eq, mem_union]
    constructor
    · intro h
      rcases le_total (Real.sqrt p*z.1) 0 with ht | ht
      · left
        have hh := (abs_le.mp (h.trans_eq (abs_of_nonpos ht)))
        constructor <;> linarith [hh.1,hh.2]
      · right
        have hh := (abs_le.mp (h.trans_eq (abs_of_nonneg ht)))
        constructor <;> linarith [hh.1,hh.2]
    · rintro (h | h)
      · have ht : Real.sqrt p*z.1 ≤ 0 := by linarith [h.1,h.2]
        rw [abs_of_nonpos ht, abs_le]
        constructor <;> linarith [h.1,h.2]
      · have ht : 0 ≤ Real.sqrt p*z.1 := by linarith [h.1,h.2]
        rw [abs_of_nonneg ht, abs_le]
        constructor <;> linarith [h.1,h.2]
  have hUnion := measureReal_union_add_inter₀ (μ := γ) hP.nullMeasurableSet
    (s := N)
  have hInterReal : γ.real (N ∩ P) = 0 := by rw [measureReal_def, hInter, ENNReal.toReal_zero]
  rw [hInterReal, add_zero] at hUnion
  change γ.real {z : ℝ × ℝ | |Real.sqrt (1-p)*z.2| ≤ |Real.sqrt p*z.1|} = _
  rw [he, hUnion, hPprob, hNprob]
  ring

/-- For `0 ≤ p ≤ 1`, the probability of
`|sqrt(1-p) Z₂| ≤ |sqrt p Z₁|` is `1/2 + arcsin(2p-1)/π` for independent
standard Gaussians. [OD14, §5.2; She99]

**Proof sketch.** The window has twice the corresponding negative-quadrant
probability. Apply Sheppard's formula and rewrite the complementary inverse
trigonometric functions. -/
lemma gaussian_scaled_abs_window {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    ((standardGaussianMeasure.prod standardGaussianMeasure)
      {z | |Real.sqrt (1-p)*z.2| ≤ |Real.sqrt p*z.1|}).toReal =
      1/2 + Real.arcsin (2*p-1) / Real.pi := by
  rw [gaussian_scaled_abs_window_eq_twice_quadrant hp, sheppard_formula
    (show 2*p-1 ∈ Icc (-1:ℝ) 1 from ⟨by linarith [hp.1],by linarith [hp.2]⟩),
    Real.arccos_eq_pi_div_two_sub_arcsin]
  field_simp
  ring
end BooleanAnalysis.ThresholdFunctions

