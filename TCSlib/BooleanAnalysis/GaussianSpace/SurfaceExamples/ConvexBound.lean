/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceExamples.HalfspaceBound
import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceExamples.SoftmaxDimension
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Compactness.Lindelof

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Ball's Gaussian surface area bound for convex sets

## Main definitions

Finite closed halfspace intersections use coordinate dot products.

## Main results

The uniform surface area bound for finite halfspace intersections extends to
all measurable convex sets. In positive dimension their Gaussian surface
area is at most six times the fourth root of the dimension.

## References

* [Bal93] K. Ball, The reverse isoperimetric problem for Gaussian measure,
  Discrete and Computational Geometry 10 (1993), 411–420, Theorem 4.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace BooleanAnalysis.GaussianSpace

open ThresholdFunctions

private abbrev Vec (n : ℕ) := Fin n → ℝ
private abbrev Pair (n : ℕ) := Vec n × Vec n
local notation "γ" => Measure.pi (fun _ : Fin _ => standardGaussianMeasure)
local notation "ρ" => ContinuousLinearMap.rotation

private local instance : IsProbabilityMeasure standardGaussianMeasure :=
  standardGaussianMeasure_eq ▸ inferInstance

/-- Closing a measurable convex set leaves its Gaussian surface area unchanged.
The additional points lie on the frontier, which has Haar measure zero. -/
private lemma surfaceArea_closure_convex {n : ℕ} {A : Set (Vec n)}
    (hA : MeasurableSet A) (hconv : Convex ℝ A) :
    gaussianSurfaceArea (closure A) = gaussianSurfaceArea A := by
  have hnull : (γ) (frontier A) = 0 := by
    have habs : (γ : Measure (Vec n)) ≪ volume := by
      rw [standardGaussianMeasure_eq, pi_gaussianReal_eq_withDensity _ _ one_ne_zero, volume_pi]
      exact withDensity_absolutelyContinuous _ _
    exact habs (hconv.addHaar_frontier volume)
  apply surfaceArea_congr_ae isClosed_closure.measurableSet hA
  have hAE : ∀ᵐ x ∂(γ : Measure (Vec n)), x ∉ frontier A := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using hnull
  filter_upwards [hAE] with x hx
  exact ⟨fun h => interior_subset (by
    by_contra hi
    exact hx ⟨h, hi⟩), fun h => subset_closure h⟩

/-- A closed convex set in a finite real coordinate space can be written as an
intersection of a sequence of closed halfspaces.

**Proof sketch.** Separation gives an open halfspace around each point of
the complement. Take a countable subcover and complement it. -/
private lemma exists_halfspace_sequence_of_closed_convex {n : ℕ} {A : Set (Vec n)}
    (hclosed : IsClosed A) (hconv : Convex ℝ A) :
    ∃ a : ℕ → Vec n, ∃ b : ℕ → ℝ, A = {x | ∀ j, ∑ i, a j i * x i ≤ b j} := by
  classical
  let I := {p : (Vec n →L[ℝ] ℝ) × ℝ // ∀ x ∈ A, p.1 x ≤ p.2}
  let U (p : I) : Set (Vec n) := {x | p.val.2 < p.val.1 x}
  letI : Nonempty I := ⟨⟨(0, 0), by simp⟩⟩
  have hcover : Aᶜ ⊆ ⋃ p, U p := by
    intro x hx
    obtain ⟨l, r, hl, hx⟩ := geometric_hahn_banach_closed_point hconv hclosed hx
    exact Set.mem_iUnion.mpr ⟨⟨(l, r), fun y hy => (hl y hy).le⟩, hx⟩
  obtain ⟨p, hp⟩ := (HereditarilyLindelof_LindelofSets Aᶜ).indexed_countable_subcover U
    (fun p => isOpen_lt continuous_const p.val.1.continuous) hcover
  refine ⟨fun j i => (p j).val.1 (Pi.single i 1), fun j => (p j).val.2, ?_⟩
  have hform (j : ℕ) (x : Vec n) : ∑ i, (p j).val.1 (Pi.single i 1) * x i =
      (p j).val.1 x := by
    change _ = (p j).val.1.toLinearMap x
    rw [(p j).val.1.toLinearMap.pi_apply_eq_sum_univ x]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
    have hunit : (Pi.single i (1 : ℝ) : Vec n) = (fun k => if i = k then 1 else 0) := by
      funext k
      simp [Pi.single_apply, eq_comm]
    rw [hunit]
    rfl
  ext x
  simp only [Set.mem_setOf_eq, hform]
  refine ⟨fun hx j => (p j).property x hx, fun hx => ?_⟩
  by_contra hx'
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hp hx')
  exact (not_lt_of_ge (hx j)) hj

/-- Gaussian surface area is bounded by any uniform upper bound for a sequence
of measurable sets whose membership eventually agrees with that of the limit.

**Proof sketch.** Eventual membership agreement gives eventual agreement of
each coupled pair's disagreement indicator. Fatou gives the fixed-angle
bound, and the positive-angle limit recovers surface area. -/
private lemma surfaceArea_le_of_eventually_mem {n : ℕ} {A : Set (Vec n)}
    {B : ℕ → Set (Vec n)} (hA : MeasurableSet A) (hB : ∀ k, MeasurableSet (B k))
    (hmem : ∀ x, ∀ᶠ k in atTop, x ∈ B k ↔ x ∈ A) {C : ℝ≥0∞}
    (hbound : ∀ k, gaussianSurfaceArea (B k) ≤ C) :
    gaussianSurfaceArea A ≤ C := by
  apply le_of_tendsto (surfaceArea_rotation_limit hA)
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  change 0 < θ at hθ
  let R : Pair n → Vec n := fun z => (ρ θ z).1
  let D (S : Set (Vec n)) : Set (Pair n) := {z | ¬ (z.1 ∈ S ↔ R z ∈ S)}
  let ν : Measure (Pair n) := (γ).prod γ
  have hD (S : Set (Vec n)) (hS : MeasurableSet S) : MeasurableSet (D S) :=
    measurableSet_indicatorDisagreement hS measurable_fst
      (measurable_fst.comp (measurePreserving_gaussianRotation θ).measurable)
  have hrot (S : Set (Vec n)) :
      ENNReal.ofReal (Real.sqrt (Real.pi / 2) * rotationSensitivity S θ / θ) =
        ENNReal.ofReal (Real.sqrt (Real.pi / 2) / θ) * ν (D S) := by
    rw [mul_div_right_comm, ENNReal.ofReal_mul (div_nonneg (Real.sqrt_nonneg _) hθ.le),
      rotationSensitivity_eq, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    congr 1
  rw [hrot A, ← lintegral_indicator_one (hD A hA),
    ← lintegral_const_mul _ (measurable_one.indicator (hD A hA))]
  let q (k : ℕ) (z : Pair n) :=
    ENNReal.ofReal (Real.sqrt (Real.pi / 2) / θ) * (D (B k)).indicator 1 z
  calc
    _ = ∫⁻ z : Pair n, liminf (fun k => q k z) atTop ∂ν := by
      apply lintegral_congr
      intro z
      symm
      apply Tendsto.liminf_eq
      apply tendsto_const_nhds.congr'
      filter_upwards [hmem z.1, hmem (R z)] with k hx hy
      have heq : z ∈ D (B k) ↔ z ∈ D A := by
        simp only [D, Set.mem_setOf_eq, hx, hy]
      by_cases hz : z ∈ D A <;> simp [q, heq, hz]
    _ ≤ liminf (fun k => ∫⁻ z : Pair n, q k z ∂ν) atTop :=
      lintegral_liminf_le fun k =>
        measurable_const.mul (measurable_one.indicator (hD (B k) (hB k)))
    _ ≤ C := by
      refine (liminf_le_liminf ?_).trans (liminf_const C).le
      filter_upwards [] with k
      dsimp only [q]
      rw [lintegral_const_mul _ (measurable_one.indicator (hD (B k) (hB k))),
        lintegral_indicator_one (hD (B k) (hB k)), ← hrot]
      exact (rotationSensitivity_le_surfaceArea (hB k) θ hθ).trans (hbound k)

/-- A dimension-wise uniform upper bound for finite intersections of closed
halfspaces extends to all measurable convex sets.

**Proof sketch.** Close the set, write it as a countable intersection of
halfspaces, and use the finite prefixes to obtain eventual membership
agreement. -/
theorem surfaceArea_bound_convex_of_halfspaces {n : ℕ} {C : ℝ≥0∞}
    (hfinite : ∀ m : ℕ, ∀ (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
      gaussianSurfaceArea {x | ∀ j, ∑ i, a j i * x i ≤ b j} ≤ C)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) (hconv : Convex ℝ A) :
    gaussianSurfaceArea A ≤ C := by
  rw [← surfaceArea_closure_convex hA hconv]
  obtain ⟨a, b, hab⟩ := exists_halfspace_sequence_of_closed_convex isClosed_closure hconv.closure
  let B (k : ℕ) : Set (Vec n) := {x | ∀ j : Fin k, ∑ i, a j i * x i ≤ b j}
  have hB (k : ℕ) : MeasurableSet (B k) :=
    (isClosed_halfspace_intersection (fun j : Fin k => a j) (fun j => b j)).measurableSet
  refine surfaceArea_le_of_eventually_mem (B := B) isClosed_closure.measurableSet
    hB ?_ (fun k => hfinite k _ _)
  intro x
  rw [hab]
  change ∀ᶠ k in atTop, (∀ j : Fin k, ∑ i, a j i * x i ≤ b j) ↔
    (∀ j : ℕ, ∑ i, a j i * x i ≤ b j)
  by_cases hx : ∀ j : ℕ, ∑ i, a j i * x i ≤ b j
  · exact Eventually.of_forall fun _ => iff_of_true (fun j => hx j) hx
  · push_neg at hx
    obtain ⟨j, hj⟩ := hx
    filter_upwards [eventually_gt_atTop j] with k hk
    exact iff_of_false (fun h => hj.not_ge (h ⟨j, hk⟩)) (fun h => hj.not_ge (h j))


/-- Every measurable convex set in positive dimension has Gaussian surface
area at most six times the fourth root of its dimension. [Bal93, Theorem 4]
The constant six comes from the smooth approximation estimates below.

**Proof sketch.** Reduce to finite intersections of closed halfspaces, and
normalize their nontrivial constraints. The smooth approximation estimates
give `4R + √(2n)/R`. Choose `R = √(√n)` and use `√(2n) ≤ 2R²`. -/
lemma surfaceArea_convex_dimension_bound {n : ℕ} (hn : 0 < n)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) (hconv : Convex ℝ A) :
    gaussianSurfaceArea A ≤ ENNReal.ofReal (6 * (n : ℝ) ^ (1 / 4 : ℝ)) := by
  let R := Real.sqrt (Real.sqrt (n : ℝ))
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hR : 1 ≤ R := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by simpa using Real.sqrt_le_sqrt hn')
  have hRp : 0 < R := by linarith
  have hrpow : R = (n : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp only [R]
    rw [Real.sqrt_eq_rpow (Real.sqrt (n : ℝ)), Real.sqrt_eq_rpow (n : ℝ),
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hnum : Real.sqrt (2 * (n : ℝ)) / R ≤ 2 * R := by
    apply (div_le_iff₀ hRp).mpr
    rw [mul_assoc, ← pow_two, Real.sq_sqrt (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)),
          show Real.sqrt 4 = 2 by norm_num]
  refine surfaceArea_bound_convex_of_halfspaces (fun m a t => ?_) hA hconv
  rcases exists_unit_normals_of_halfspaces a t with he | ⟨_, _, b, s, hb, he⟩
  · rw [he, surfaceArea_empty]
    exact zero_le _
  rw [he]
  calc
    _ ≤ ENNReal.ofReal (4 * R + Real.sqrt (2 * (n : ℝ)) / R) := by
      apply surfaceArea_le_of_gradient_approximation
        (f := fun q => PolytopeSoftmax.inside b s ((q + 1 : ℝ)^2) (q + 1))
        (L := fun q => PolytopeSoftmax.differential b s ((q + 1 : ℝ)^2) (q + 1))
        (isClosed_halfspace_intersection b s).measurableSet
        (fun q => PolytopeSoftmax.hasFDerivAt_inside b s _ _)
        (fun q => PolytopeSoftmax.continuous_differential b s _ _)
        (PolytopeSoftmax.tendsto_inside b s)
      exact PolytopeSoftmax.eventually_lintegral_gradient_dimension_le b s hb hR
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [← hrpow]; linarith)

/-- Gaussian rotation on the zero-dimensional vector space has no
disagreements, so every measurable set has area zero. -/
lemma surfaceArea_zero_dim {A : Set (Fin 0 → ℝ)} (hA : MeasurableSet A) :
    gaussianSurfaceArea A = 0 := by
  apply tendsto_nhds_unique (surfaceArea_rotation_limit hA)
  convert tendsto_const_nhds using 1
  funext θ
  rw [rotationSensitivity_eq]
  have hset : {z : (Fin 0 → ℝ) × (Fin 0 → ℝ) |
      ¬ (z.1 ∈ A ↔ (fun i => Real.cos θ * z.1 i + Real.sin θ * z.2 i) ∈ A)} = ∅ := by
    ext z
    rw [Set.mem_setOf_eq, Subsingleton.elim (fun i => Real.cos θ * z.1 i + Real.sin θ * z.2 i) z.1]
    simp
  simp [hset]

end BooleanAnalysis.GaussianSpace
