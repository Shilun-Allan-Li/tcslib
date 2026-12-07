/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.MaxCutDefinitions
import TCSlib.BooleanAnalysis.GaussianSpace.Borell.Halfspace

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Gaussian hyperplane disagreement and rounding

## Main definitions

The graph objectives and Gaussian rounding maps are defined in `MaxCutDefinitions`.

## Main results

The normalized-angle disagreement probability and exact expected cut formula.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.7, equations (11.34)–(11.36),
  Theorem 11.72 and Example 11.73.
* [GW95] M. Goemans and D. Williamson, Improved approximation algorithms for
  maximum cut and satisfiability problems using semidefinite programming,
  Journal of the ACM 42 (1995), 1115–1145.
-/

open MeasureTheory
open scoped BigOperators

namespace BooleanAnalysis.GaussianSpace.MaxCut

open Hypercontractivity ThresholdFunctions

/-- Gaussian hyperplane disagreement equals the normalized angle between two
unit coefficient vectors. [OD14, §5.2, Sheppard's Formula; §11.7, (11.34)]

**Proof sketch.** The two projections have the correlated Gaussian joint law
with correlation their coefficient inner product. Each lower half-line has
probability one half, and Sheppard's formula evaluates their intersection.
The symmetric difference therefore has probability equal to the normalized
angle. Gaussian nonatomicity removes the zero-projection boundaries. -/
lemma integral_gaussianProjection_disagreement {n : ℕ} (a b : Fin n → ℝ)
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1) :
    (∫ g, (if decide (0 ≤ ∑ i, a i * g i) ≠
        decide (0 ≤ ∑ i, b i * g i) then (1 : ℝ) else 0)
      ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure)) =
      Real.arccos (∑ i, a i * b i) / Real.pi := (by
  classical
  letI : IsProbabilityMeasure standardGaussianMeasure :=
    inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))
  letI : NoAtoms standardGaussianMeasure := ProbabilityTheory.noAtoms_gaussianReal (by norm_num)
  let μ := Measure.pi fun _ : Fin n => standardGaussianMeasure
  let X := fun g : Fin n → ℝ => ∑ i, a i * g i
  let Y := fun g : Fin n → ℝ => ∑ i, b i * g i
  let ρ := ∑ i, a i * b i
  let A := {g | X g ≤ 0}
  let B := {g | Y g ≤ 0}
  have hX := measurePreserving_gaussianProjection a ha
  have hY := measurePreserving_gaussianProjection b hb
  have hmA : MeasurableSet A := measurableSet_le hX.measurable measurable_const
  have hmB : MeasurableSet B := measurableSet_le hY.measurable measurable_const
  have hA : μ.real A = 1 / 2 := by
    change (μ (X ⁻¹' Set.Iic 0)).toReal = _
    rw [← Measure.map_apply hX.measurable measurableSet_Iic, hX.map_eq]
    exact (standardGaussianCDF_eq 0).symm.trans standardGaussianCDF_zero
  have hB : μ.real B = 1 / 2 := by
    change (μ (Y ⁻¹' Set.Iic 0)).toReal = _
    rw [← Measure.map_apply hY.measurable measurableSet_Iic, hY.map_eq]
    exact (standardGaussianCDF_eq 0).symm.trans standardGaussianCDF_zero
  have hquad : μ.real (A ∩ B) = gaussianQuadrantProbability ρ := by
    have h := congrArg (fun ν : Measure (ℝ × ℝ) => ν (Set.Iic 0 ×ˢ Set.Iic 0))
      (gaussian_projection_pair_law a b ha hb ρ rfl)
    dsimp only at h
    rw [Measure.map_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic),
      Measure.map_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic)] at h
    exact congrArg ENNReal.toReal h
  have hρ : ρ ∈ Set.Icc (-1 : ℝ) 1 := by
    have hs : ρ ^ 2 ≤ 1 := by
      simpa only [ha, hb, one_mul] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    constructor <;> nlinarith
  have hX0 : ∀ᵐ g ∂μ, X g ≠ 0 :=
    hX.quasiMeasurePreserving.ae (show ∀ᵐ t ∂standardGaussianMeasure, t ≠ (0 : ℝ) from by simp [ae_iff])
  have hY0 : ∀ᵐ g ∂μ, Y g ≠ 0 :=
    hY.quasiMeasurePreserving.ae (show ∀ᵐ t ∂standardGaussianMeasure, t ≠ (0 : ℝ) from by simp [ae_iff])
  have heq : (fun g => if decide (0 ≤ X g) ≠ decide (0 ≤ Y g) then (1 : ℝ) else 0) =ᵐ[μ]
      (symmDiff A B).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hX0, hY0] with g hx hy
    have hx' : (0 ≤ X g) ↔ ¬ X g ≤ 0 := by
      constructor
      · exact fun h hc => hx (le_antisymm hc h)
      · exact fun h => (lt_of_not_ge h).le
    have hy' : (0 ≤ Y g) ↔ ¬ Y g ≤ 0 := by
      constructor
      · exact fun h hc => hy (le_antisymm hc h)
      · exact fun h => (lt_of_not_ge h).le
    by_cases hx'' : X g ≤ 0 <;> by_cases hy'' : Y g ≤ 0 <;>
      simp [Set.mem_symmDiff, A, B, hx', hy', hx'', hy'']
  change (∫ g, (if decide (0 ≤ X g) ≠ decide (0 ≤ Y g) then (1 : ℝ) else 0) ∂μ) = _
  rw [integral_congr_ae heq, integral_indicator_const (1 : ℝ) (hmA.symmDiff hmB)]
  simp only [smul_eq_mul, mul_one]
  have hdA := measureReal_inter_add_diff (μ := μ) (s := A) hmB
  have hdB := measureReal_inter_add_diff (μ := μ) (s := B) hmA
  rw [Set.inter_comm B A] at hdB
  rw [measureReal_symmDiff_eq hmA hmB]
  rw [hA, hquad] at hdA
  rw [hB, hquad] at hdB
  rw [sheppard_formula hρ] at hdA hdB
  change μ.real (A \ B) + μ.real (B \ A) = Real.arccos ρ / Real.pi
  field_simp at hdA hdB ⊢
  nlinarith
)

/-- Expected Gaussian rounding value is the weighted sum of normalized angles.
[OD14, equation (11.34)] **Proof sketch.** The two endpoint projections are
correlated standard Gaussians. Sheppard gives disagreement angle divided by π;
linearity sums the finitely many edge contributions. -/
theorem integral_gaussianRounding {n : ℕ} (G : WeightedDigraph (Fin n))
    (U : Fin n → EuclideanSpace ℝ (Fin n)) (hU : IsSDPAssignment U) :
    (∫ g, cutValue G (gaussianRounding U g)
      ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure)) =
      ∑ v, ∑ w, G.edgeWeight v w * (Real.arccos (inner ℝ (U v) (U w)) / Real.pi) := (by
  classical
  letI : IsProbabilityMeasure standardGaussianMeasure :=
    inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))
  have hin (a b : EuclideanSpace ℝ (Fin n)) :
      inner ℝ a b = ∑ i, a i * b i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have hunit (v : Fin n) : ∑ i, (U v i) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (U v)
    simpa only [hU v, one_pow, Real.norm_eq_abs, sq_abs] using h.symm
  let C := fun v w (g : Fin n → ℝ) =>
    decide (0 ≤ ∑ i, U v i * g i) ≠ decide (0 ≤ ∑ i, U w i * g i)
  have hm (v w : Fin n) : MeasurableSet {g | C v w g} := by
    have hA : MeasurableSet {g : Fin n → ℝ | 0 ≤ ∑ i, U v i * g i} :=
      measurableSet_le measurable_const (by fun_prop)
    have hB : MeasurableSet {g : Fin n → ℝ | 0 ≤ ∑ i, U w i * g i} :=
      measurableSet_le measurable_const (by fun_prop)
    convert hA.symmDiff hB using 1
    ext g
    dsimp only [C]
    by_cases ha : 0 ≤ ∑ i, U v i * g i <;>
      by_cases hb : 0 ≤ ∑ i, U w i * g i <;>
      simp [Set.mem_symmDiff, ha, hb]
  have hi (v w : Fin n) :
      Integrable (fun g => if C v w g then G.edgeWeight v w else 0)
        (Measure.pi fun _ : Fin n => standardGaussianMeasure) := by
    convert (integrable_const (μ := Measure.pi fun _ : Fin n => standardGaussianMeasure)
      (G.edgeWeight v w)).indicator (hm v w) using 1
    funext g
    by_cases h : C v w g <;> simp [h]
  change (∫ g, ∑ v, ∑ w, if gaussianRounding U g v ≠ gaussianRounding U g w
    then G.edgeWeight v w else 0 ∂_) = _
  simp only [show ∀ g v, gaussianRounding U g v =
    decide (0 ≤ ∑ i, U v i * g i) by
      intro g v
      change decide (0 ≤ inner ℝ (U v) (WithLp.toLp 2 g)) = _
      rw [hin]]
  rw [integral_finset_sum _ (fun v _ =>
    integrable_finset_sum _ (fun w _ => hi v w))]
  apply Finset.sum_congr rfl
  intro v _
  rw [integral_finset_sum _ (fun w _ => hi v w)]
  apply Finset.sum_congr rfl
  intro w _
  have heq : (fun g => if C v w g then G.edgeWeight v w else 0) =
      (fun g => G.edgeWeight v w * (if C v w g then (1 : ℝ) else 0)) := by
    funext g
    split <;> simp_all
  change (∫ g, if C v w g then G.edgeWeight v w else 0 ∂_) = _
  rw [heq, integral_const_mul, integral_gaussianProjection_disagreement _ _ (hunit v) (hunit w), hin]
)

end BooleanAnalysis.GaussianSpace.MaxCut
