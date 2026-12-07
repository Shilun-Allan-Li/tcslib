/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceApproximation
import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceExamples.SoftmaxCount

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Gaussian surface area of halfspace intersections

## Main definitions

Halfspaces use linear scores on the existing Gaussian vector carrier.

## Main results

A finite halfspace intersection admits a unit-normal presentation whenever its
zero-normal constraints are consistent. An intersection of at least two
halfspaces has Gaussian surface area at most twice the square root of the
logarithm of the number of constraints.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.4, Example 11.50.
* [Naz03] F. Nazarov, On the maximal perimeter of a convex set in Rn with respect
  to a Gaussian measure, Geometric Aspects of Functional Analysis (2003), 169–187.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace BooleanAnalysis.GaussianSpace

open ThresholdFunctions

/-- The empty set has zero Gaussian surface area. [OD14, Def. 11.48] -/
lemma surfaceArea_empty {n : ℕ} : gaussianSurfaceArea (∅ : Set (Fin n → ℝ)) = 0 := by
  apply tendsto_nhds_unique (surfaceArea_rotation_limit MeasurableSet.empty)
  convert tendsto_const_nhds using 1
  funext θ
  simp [rotationSensitivity_eq]

/-- A finite intersection of closed halfspaces is either empty or admits a
unit-normal presentation with at most the original number of inequalities.

**Proof sketch.** A zero normal either gives an impossible inequality or can
be discarded. Divide the remaining inequalities by their Euclidean norms. -/
lemma exists_unit_normals_of_halfspaces {n m : ℕ}
    (a : Fin m → Fin n → ℝ) (t : Fin m → ℝ) :
    {x : Fin n → ℝ | ∀ j, ∑ i, a j i * x i ≤ t j} = (∅ : Set (Fin n → ℝ)) ∨
      ∃ k ≤ m, ∃ (b : Fin k → Fin n → ℝ) (s : Fin k → ℝ), (∀ j, ∑ i, b j i ^ 2 = 1) ∧
        {x : Fin n → ℝ | ∀ j, ∑ i, a j i * x i ≤ t j} =
          {x : Fin n → ℝ | ∀ j, ∑ i, b j i * x i ≤ s j} := by
  classical
  let r (j : Fin m) := Real.sqrt (∑ i, a j i ^ 2)
  have hr0 (j : Fin m) : 0 ≤ r j := Real.sqrt_nonneg _
  have hrsq (j : Fin m) : r j ^ 2 = ∑ i, a j i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (a j i))
  have hz {j : Fin m} (hj : r j = 0) (i : Fin n) : a j i = 0 := by
    have hi := Finset.single_le_sum (f := fun i => a j i ^ 2)
      (fun i _ => sq_nonneg (a j i)) (Finset.mem_univ i)
    rw [← hrsq, hj] at hi
    nlinarith
  by_cases hbad : ∃ j, r j = 0 ∧ t j < 0
  · obtain ⟨j, hj, ht⟩ := hbad
    left
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := hx j
    simp only [hz hj, zero_mul, Finset.sum_const_zero] at h
    exact ht.not_ge h
  right
  let I := {j : Fin m // 0 < r j}
  let k := Fintype.card I
  let e : Fin k ≃ I := (Fintype.equivFin I).symm
  let idx (j : Fin k) : Fin m := (e j).val
  have hk : k ≤ m := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (Subtype.val : I → Fin m) Subtype.val_injective
  refine ⟨k, hk,
    fun j i => a (idx j) i / r (idx j), fun j => t (idx j) / r (idx j), ?_, ?_⟩
  · intro j
    simp only [div_pow, ← Finset.sum_div, ← hrsq]
    exact div_self (pow_ne_zero _ (show 0 < r (idx j) from (e j).property).ne')
  · have hconstraint (x : Fin n → ℝ) (j : Fin k) :
        (∑ i, a (idx j) i / r (idx j) * x i ≤ t (idx j) / r (idx j)) ↔
          ∑ i, a (idx j) i * x i ≤ t (idx j) := by
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      exact div_le_div_iff_of_pos_right (show 0 < r (idx j) from (e j).property)
    ext x
    simp only [Set.mem_setOf_eq, hconstraint]
    refine ⟨fun hx j => hx (idx j), fun hx j => ?_⟩
    by_cases hj : 0 < r j
    · simpa [idx] using hx (e.symm ⟨j, hj⟩)
    · have hj0 : r j = 0 := le_antisymm (le_of_not_gt hj) (hr0 j)
      simpa only [hz hj0, zero_mul, Finset.sum_const_zero] using
        le_of_not_gt (fun ht => hbad ⟨j, hj0, ht⟩)

/-- An intersection of closed affine halfspaces is closed. -/
lemma isClosed_halfspace_intersection {n : ℕ} {ι : Type*}
    (a : ι → Fin n → ℝ) (t : ι → ℝ) :
    IsClosed {x : Fin n → ℝ | ∀ j, ∑ i, a j i * x i ≤ t j} := by
  rw [show {x : Fin n → ℝ | ∀ j, ∑ i, a j i * x i ≤ t j} =
    ⋂ j, {x : Fin n → ℝ | ∑ i, a j i * x i ≤ t j} by ext; simp]
  exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const

/-- An intersection of `m ≥ 2` closed halfspaces has Gaussian surface area at
most `2 √(log m)`. [OD14, Example 11.50; Naz03, Gaussian polytope bound]

**Proof sketch.** Normalize the nontrivial inequalities, then use the uniform
gradient bound for the corresponding smooth indicators. At most `m` unit
normals remain, so the logarithm in the gradient bound is at most
`log (m + 1) ≤ 2 log m`. -/
theorem surfaceArea_halfspace_intersection_bound {n m : ℕ} (hm : 2 ≤ m)
    (a : Fin m → Fin n → ℝ) (t : Fin m → ℝ) :
    gaussianSurfaceArea {x : Fin n → ℝ | ∀ j, ∑ i, a j i * x i ≤ t j} ≤
      ENNReal.ofReal (2 * Real.sqrt (Real.log (m : ℝ))) := by
  rcases exists_unit_normals_of_halfspaces a t with he | ⟨k, hk, b, s, hb, he⟩
  · rw [he, surfaceArea_empty]
    exact zero_le _
  · rw [he]
    calc
      _ ≤ ENNReal.ofReal (Real.sqrt (2 * Real.log ((k : ℝ) + 1))) := by
        apply surfaceArea_le_of_gradient_approximation
          (f := fun q => PolytopeSoftmax.inside b s ((q + 1 : ℝ)^2) (q + 1))
          (L := fun q => PolytopeSoftmax.differential b s ((q + 1 : ℝ)^2) (q + 1))
          (isClosed_halfspace_intersection b s).measurableSet
          (fun q => PolytopeSoftmax.hasFDerivAt_inside b s _ _)
          (fun q => PolytopeSoftmax.continuous_differential b s _ _)
          (PolytopeSoftmax.tendsto_inside b s)
        apply Eventually.of_forall
        intro q
        simpa only [Fintype.card_fin] using
          PolytopeSoftmax.lintegral_gradient_le b s _ _ hb (sq_nonneg ((q : ℝ) + 1))
      _ ≤ _ := by
        have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
        have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
        have hlog : Real.log ((k : ℝ) + 1) ≤ 2 * Real.log (m : ℝ) := by
          rw [← show Real.log ((m : ℝ)^2) = 2 * Real.log (m : ℝ) by
            rw [Real.log_pow, Nat.cast_ofNat]]
          exact Real.log_le_log (by positivity) (by nlinarith)
        apply ENNReal.ofReal_le_ofReal
        rw [← show Real.sqrt (4 * Real.log (m : ℝ)) = 2 * Real.sqrt (Real.log (m : ℝ)) by
          rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show (4 : ℝ) = 2^2 by norm_num,
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
        exact Real.sqrt_le_sqrt (by linarith)

end BooleanAnalysis.GaussianSpace
