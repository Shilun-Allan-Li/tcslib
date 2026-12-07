/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.MaxCutDefinitions
import Mathlib.Topology.Order.Compact

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Max-Cut and its semidefinite relaxation

## Main definitions

The graph objectives and Gaussian rounding maps are defined in `MaxCutDefinitions`.

## Main results

SDP attainment, feasible objective bounds, and the Max-Cut relaxation bound.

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

/-- A valid graph admits an optimal unit-vector SDP assignment.
[OD14, §11.7, (SDP)] **Proof sketch.** The finite product of unit spheres is
compact and nonempty; the SDP objective is continuous. -/
theorem exists_sdp_optimizer {n : ℕ} (G : WeightedDigraph (Fin n)) (hG : IsValid G) :
    ∃ U : Fin n → EuclideanSpace ℝ (Fin n),
      IsSDPAssignment U ∧ sdpValue G U = sdpOptimum G := (by
  classical
  have hcompact : IsCompact {U : Fin n → EuclideanSpace ℝ (Fin n) | IsSDPAssignment U} := by
    have hs := isCompact_pi_infinite (fun _ : Fin n =>
      isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    simpa only [Metric.mem_sphere, dist_zero_right] using hs
  have hne : {U : Fin n → EuclideanSpace ℝ (Fin n) | IsSDPAssignment U}.Nonempty := by
    refine ⟨fun v => EuclideanSpace.single v 1, ?_⟩
    intro v
    simp only [EuclideanSpace.norm_single, norm_one]
  have hcontinuous : Continuous (sdpValue G) := by
    change Continuous (fun U : Fin n → EuclideanSpace ℝ (Fin n) => ∑ v, ∑ w, G.edgeWeight v w *
      ((1 - inner ℝ (U v) (U w)) / 2))
    apply continuous_finset_sum
    intro v _
    apply continuous_finset_sum
    intro w _
    exact continuous_const.mul ((continuous_const.sub
      ((continuous_apply v).inner (𝕜 := ℝ) (continuous_apply w))).div_const 2)
  obtain ⟨U, hU, hmax⟩ := hcompact.exists_sSup_image_eq hne hcontinuous.continuousOn
  refine ⟨U, hU, ?_⟩
  change sdpValue G U = sSup _
  rw [← hmax]
  rfl
)

/-- Every feasible SDP value of a normalized nonnegative graph is at most one.
[OD14, §11.7, (SDP)] **Proof sketch.** Cauchy–Schwarz bounds each unit-vector
inner product below by minus one, so each edge contribution is at most its weight. -/
lemma sdpValue_le_one {n : ℕ} (G : WeightedDigraph (Fin n)) (hG : IsValid G)
    (U : Fin n → EuclideanSpace ℝ (Fin n)) (hU : IsSDPAssignment U) :
    sdpValue G U ≤ 1 := by
  change (∑ v, ∑ w, G.edgeWeight v w * ((1 - inner ℝ (U v) (U w)) / 2)) ≤ 1
  calc
    _ ≤ ∑ v, ∑ w, G.edgeWeight v w * 1 := by
      apply Finset.sum_le_sum
      intro v _
      apply Finset.sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_left _ (hG.1 v w)
      have h := (abs_le.mp (abs_real_inner_le_norm (U v) (U w))).1
      rw [hU v, hU w] at h
      linarith
    _ = 1 := by simpa only [mul_one] using hG.2.2.1

/-- Every feasible assignment lies below the SDP optimum.
[OD14, §11.7, (SDP)] **Proof sketch.** The feasible objective set is bounded
above by one, so its supremum dominates each member. -/
lemma sdpValue_le_sdpOptimum {n : ℕ} (G : WeightedDigraph (Fin n)) (hG : IsValid G)
    (U : Fin n → EuclideanSpace ℝ (Fin n)) (hU : IsSDPAssignment U) :
    sdpValue G U ≤ sdpOptimum G := (by
  change sdpValue G U ≤ sSup _
  refine le_csSup ?_ ⟨U, hU, rfl⟩
  exact ⟨1, by rintro s ⟨V, hV, rfl⟩; exact sdpValue_le_one G hG V hV⟩
)

/-- The unit-vector SDP relaxes Max-Cut. [OD14, §11.7, before (11.34)]
**Proof sketch.** Embed each sign assignment into a common coordinate axis;
its inner-product objective equals its cut value, then maximize. -/
theorem optimum_le_sdpOptimum {n : ℕ} (G : WeightedDigraph (Fin n)) (hG : IsValid G) :
    optimum G ≤ sdpOptimum G := (by
  classical
  have hembed : ∀ F : Fin n → Bool, ∃ U, IsSDPAssignment U ∧ sdpValue G U = cutValue G F := by
    intro F
    classical
    have hn : n ≠ 0 := by
      intro he
      subst n
      have h := hG.2.2.1
      norm_num at h
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let U : Fin n → EuclideanSpace ℝ (Fin n) :=
      fun v => EuclideanSpace.single i (if F v then 1 else -1)
    refine ⟨U, ?_, ?_⟩
    · intro v
      change ‖EuclideanSpace.single i (if F v then (1 : ℝ) else -1)‖ = 1
      rw [EuclideanSpace.norm_single]
      cases F v <;> norm_num
    · change (∑ v, ∑ w, G.edgeWeight v w *
        ((1 - inner ℝ (U v) (U w)) / 2)) =
          ∑ v, ∑ w, if F v ≠ F w then G.edgeWeight v w else 0
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro w _
      change G.edgeWeight v w *
        ((1 - inner ℝ (EuclideanSpace.single i (if F v then (1 : ℝ) else -1))
          (EuclideanSpace.single i (if F w then (1 : ℝ) else -1))) / 2) = _
      cases F v <;> cases F w <;> simp [EuclideanSpace.inner_single_left]
  change sSup (Set.range (cutValue G)) ≤ sdpOptimum G
  apply csSup_le (Set.range_nonempty _)
  rintro s ⟨F, rfl⟩
  obtain ⟨U, hU, hvalue⟩ := hembed F
  rw [← hvalue]
  exact sdpValue_le_sdpOptimum G hG U hU
)

/-- Nonnegative graph weights give nonnegative cut values.
[OD14, §11.7] **Proof sketch.** Every summand is either a nonnegative edge weight or zero. -/
lemma cutValue_nonneg {n : ℕ} (G : WeightedDigraph (Fin n)) (hG : IsValid G)
    (F : Fin n → Bool) : 0 ≤ cutValue G F := by
  change 0 ≤ ∑ v, ∑ w, if F v ≠ F w then G.edgeWeight v w else 0
  apply Finset.sum_nonneg
  intro v _
  apply Finset.sum_nonneg
  intro w _
  split
  · exact hG.1 v w
  · exact le_rfl

end BooleanAnalysis.GaussianSpace.MaxCut
