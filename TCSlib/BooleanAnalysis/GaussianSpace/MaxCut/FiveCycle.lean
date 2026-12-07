/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.SDP
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.Guarantees

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# The five-cycle integrality gap

## Main definitions

The graph objectives and Gaussian rounding maps are defined in `MaxCutDefinitions`.

## Main results

The exact cut and SDP optima and almost-sure optimal pentagram rounding.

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

/-- The five-cycle weights are nonnegative, symmetric, normalized and loop-free. [OD14, Ex. 11.73]

**Proof sketch.** Evaluate the finite edge table; exactly ten ordered edges have weight one tenth. -/
lemma fiveCycle_valid : IsValid fiveCycle := by
  change (∀ v w : Fin 5, 0 ≤ if (v.val+1)%5=w.val ∨ (w.val+1)%5=v.val then (1:ℝ)/10 else 0) ∧
    (∀ v w : Fin 5, (if (v.val+1)%5=w.val ∨ (w.val+1)%5=v.val then (1:ℝ)/10 else 0) =
      if (w.val+1)%5=v.val ∨ (v.val+1)%5=w.val then (1:ℝ)/10 else 0) ∧
    (∑ v : Fin 5, ∑ w : Fin 5, if (v.val+1)%5=w.val ∨ (w.val+1)%5=v.val then (1:ℝ)/10 else 0) = 1 ∧
    (∀ v : Fin 5, (if (v.val+1)%5=v.val ∨ (v.val+1)%5=v.val then (1:ℝ)/10 else 0) = 0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v w; split <;> norm_num
  · intro v w; simp only [or_comm]
  · norm_num [Fin.sum_univ_succ]
  · intro v; fin_cases v <;> norm_num

/-- Every Boolean cut of the five-cycle has value at most four fifths. [OD14, Ex. 11.73]

**Proof sketch.** Evaluate the five edge disagreements for each of the 32 Boolean assignments. -/
lemma fiveCycle_cutValue_le (F : Fin 5 → Bool) : cutValue fiveCycle F ≤ 4/5 := by
  change (∑ v : Fin 5, ∑ w : Fin 5, if F v ≠ F w then
    (if (v.val+1)%5=w.val ∨ (w.val+1)%5=v.val then (1:ℝ)/10 else 0) else 0) ≤ _
  norm_num [Fin.sum_univ_succ, show (Fin.succ (2 : Fin 4) : Fin 5) = 3 from rfl,
    show (Fin.succ (Fin.succ (2 : Fin 3)) : Fin 5) = 4 from rfl]
  cases h0 : F 0 <;> cases h1 : F 1 <;> cases h2 : F 2 <;> cases h3 : F 3 <;> cases h4 : F 4 <;>
    norm_num [h0,h1,h2,h3,h4]

/-- Alternating signs around the five-cycle cut exactly four fifths of its weight. [OD14, Ex. 11.73]

**Proof sketch.** Evaluate the explicit parity assignment on the five vertices. -/
lemma fiveCycle_alternating_cut : cutValue fiveCycle (fun v => decide (v.val % 2 = 0)) = 4/5 := by
  change (∑ v : Fin 5, ∑ w : Fin 5, if decide (v.val%2=0) ≠ decide (w.val%2=0) then
    (if (v.val+1)%5=w.val ∨ (w.val+1)%5=v.val then (1:ℝ)/10 else 0) else 0) = _
  norm_num [Fin.sum_univ_succ]

/-- The five-cycle Max-Cut optimum is four fifths. [OD14, Ex. 11.73]

**Proof sketch.** Combine the universal cut bound with the alternating assignment. -/
lemma fiveCycle_optimum : optimum fiveCycle = 4/5 := by
  change sSup (Set.range (cutValue fiveCycle)) = _
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty _) (by rintro x ⟨F,rfl⟩; exact fiveCycle_cutValue_le F)
  · apply le_csSup (show BddAbove (Set.range (cutValue fiveCycle)) from
      ⟨4/5, by rintro x ⟨F,rfl⟩; exact fiveCycle_cutValue_le F⟩)
    exact ⟨fun v => decide (v.val%2=0), fiveCycle_alternating_cut⟩

/-- The planar pentagram gives unit vectors at every five-cycle vertex. [OD14, Ex. 11.73]

**Proof sketch.** Its squared norm is the sum of a squared cosine and sine. -/
lemma fiveCycleSDP_unit : IsSDPAssignment fiveCycleSDP := by
  intro v
  have hn : ‖fiveCycleSDP v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ i : Fin 5, ‖if i = 0 then Real.cos (4 * Real.pi * v.val / 5)
      else if i = 1 then Real.sin (4 * Real.pi * v.val / 5) else 0‖ ^ 2) = 1
    norm_num [Fin.sum_univ_succ,
      show (2 : Fin 5) ≠ 1 from by decide,
      show (Fin.succ (2 : Fin 4) : Fin 5) ≠ 1 from by decide,
      show (Fin.succ (Fin.succ (2 : Fin 3)) : Fin 5) ≠ 1 from by decide,
      Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (fiveCycleSDP v)]

/-- The inner product of two pentagram vectors is the cosine of their angle difference. [OD14, Ex. 11.73]

**Proof sketch.** Only the first two coordinates contribute; apply the cosine subtraction identity. -/
lemma fiveCycleSDP_inner (v w : Fin 5) :
    inner ℝ (fiveCycleSDP v) (fiveCycleSDP w) =
      Real.cos (4 * Real.pi * (v.val - (w.val : ℝ)) / 5) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply', conj_trivial]
  change (∑ i : Fin 5,
    (if i = 0 then Real.cos (4 * Real.pi * v.val / 5) else if i = 1 then Real.sin (4 * Real.pi * v.val / 5) else 0) *
    (if i = 0 then Real.cos (4 * Real.pi * w.val / 5) else if i = 1 then Real.sin (4 * Real.pi * w.val / 5) else 0)) = _
  norm_num [Fin.sum_univ_succ,
    show (2 : Fin 5) ≠ 1 from by decide,
    show (Fin.succ (2 : Fin 4) : Fin 5) ≠ 1 from by decide,
    show (Fin.succ (Fin.succ (2 : Fin 3)) : Fin 5) ≠ 1 from by decide]
  rw [← Real.cos_sub]
  congr 1
  ring

/-- The pentagram SDP value is `(1 - cos (4π/5))/2`. [OD14, Ex. 11.73]

**Proof sketch.** Every adjacent vector pair has cosine `cos (4π/5)`, including the wraparound edge by periodicity. Sum the ten equal weighted contributions. -/
lemma fiveCycle_sdpValue : sdpValue fiveCycle fiveCycleSDP =
    (1 - Real.cos (4 * Real.pi / 5)) / 2 := by
  change (∑ v : Fin 5, ∑ w : Fin 5,
    (if (v.val+1)%5=w.val ∨ (w.val+1)%5=v.val then (1:ℝ)/10 else 0) *
    ((1 - inner ℝ (fiveCycleSDP v) (fiveCycleSDP w)) / 2)) = _
  simp_rw [fiveCycleSDP_inner]
  norm_num [Fin.sum_univ_succ]
  have hw : Real.cos (4 * Real.pi * 4 / 5) = Real.cos (4 * Real.pi / 5) := by
    have heq : 4 * Real.pi * 4 / 5 = -(4 * Real.pi / 5) + 2 * (2 * Real.pi) := by ring
    rw [heq]
    simpa only [Nat.cast_ofNat, Real.cos_neg] using
      Real.cos_add_nat_mul_two_pi (-(4 * Real.pi / 5)) 2
  simp only [neg_div, Real.cos_neg, hw]
  ring

/-- Every Gaussian rounding of the five-cycle has expectation at most four fifths.
[OD14, Ex. 11.73] **Proof sketch.** Integrate the pointwise cut bound; nonnegativity
also handles the totalized integral without a separate integrability argument. -/
lemma fiveCycle_expected_cut_le (U : Fin 5 → EuclideanSpace ℝ (Fin 5)) :
    (∫ g, cutValue fiveCycle (gaussianRounding U g)
      ∂(Measure.pi fun _ : Fin 5 => standardGaussianMeasure)) ≤ 4/5 := by
  letI : IsProbabilityMeasure standardGaussianMeasure :=
    inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))
  have h := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun g => cutValue_nonneg fiveCycle fiveCycle_valid (gaussianRounding U g)))
    (integrable_const (μ := Measure.pi fun _ : Fin 5 => standardGaussianMeasure) (4/5 : ℝ))
    (Filter.Eventually.of_forall (fun g => fiveCycle_cutValue_le (gaussianRounding U g)))
  simpa using h

/-- The five-cycle SDP is bounded above by its pentagram value.
[OD14, Ex. 11.73] **Proof sketch.** An SDP optimum at least one would force
expected cut one. A smaller optimum exceeding the pentagram value defines an
arccosine angle above 4π/5; the sharp GW guarantee would force expected cut
above four fifths. Both contradict the universal cut bound. -/
lemma fiveCycle_sdpOptimum_le :
    sdpOptimum fiveCycle ≤ (1 - Real.cos (4 * Real.pi / 5)) / 2 := (by
  obtain ⟨U, hU, hopt⟩ := exists_sdp_optimizer fiveCycle fiveCycle_valid
  have hupper := fiveCycle_expected_cut_le U
  have hSlt : sdpOptimum fiveCycle < 1 := by
    by_contra hn
    have hS : 1 ≤ sdpOptimum fiveCycle := le_of_not_gt hn
    have h := goemans_williamson fiveCycle fiveCycle_valid Real.pi
      ⟨gwAngle_location.2.le, le_rfl⟩ (by simpa using hS) U hU hopt
    norm_num at h
    linarith
  by_contra hn
  have hS : (1 - Real.cos (4 * Real.pi / 5)) / 2 < sdpOptimum fiveCycle :=
    lt_of_not_ge hn
  have hSpos : 0 < sdpOptimum fiveCycle := by
    have h := Real.cos_le_one (4 * Real.pi / 5)
    linarith
  let t := Real.arccos (1 - 2 * sdpOptimum fiveCycle)
  have harg : 1 - 2 * sdpOptimum fiveCycle ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> linarith
  have htq : 4 * Real.pi / 5 < t := by
    have h := Real.arccos_lt_arccos harg.1
      (show 1 - 2 * sdpOptimum fiveCycle < Real.cos (4 * Real.pi / 5) by linarith)
      (Real.cos_le_one _)
    rw [Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h
    exact h
  have hpromise : (1 - Real.cos t) / 2 ≤ sdpOptimum fiveCycle := by
    dsimp only [t]
    rw [Real.cos_arccos harg.1 harg.2]
    linarith
  have ht : t ∈ Set.Icc gwAngle Real.pi :=
    ⟨by linarith [gwAngle_lt_three_pi_div_four, Real.pi_pos], Real.arccos_le_pi _⟩
  have h := goemans_williamson fiveCycle fiveCycle_valid t ht hpromise U hU hopt
  have htbound : (4:ℝ)/5 < t / Real.pi := (lt_div_iff₀ Real.pi_pos).2 (by linarith)
  linarith
)

/-- The five-cycle has Max-Cut value four fifths and its SDP has the exact
pentagram value. [OD14, Example 11.73]

**Proof sketch.** Every cut of an odd cycle misses an edge and an alternating
assignment misses exactly one. Evaluate the pentagram SDP assignment, then
apply the sharp rounding guarantee to rule out a larger SDP optimum. -/
theorem fiveCycle_optima :
    IsValid fiveCycle ∧ optimum fiveCycle = 4 / 5 ∧
      IsSDPAssignment fiveCycleSDP ∧
      sdpValue fiveCycle fiveCycleSDP = (1 - Real.cos (4 * Real.pi / 5)) / 2 ∧
      sdpOptimum fiveCycle = (1 - Real.cos (4 * Real.pi / 5)) / 2 := (by
    refine ⟨fiveCycle_valid, fiveCycle_optimum, fiveCycleSDP_unit, fiveCycle_sdpValue, ?_⟩
    apply le_antisymm fiveCycle_sdpOptimum_le
    rw [← fiveCycle_sdpValue]
    exact sdpValue_le_sdpOptimum fiveCycle fiveCycle_valid fiveCycleSDP fiveCycleSDP_unit
  
)

/-- Gaussian rounding of the five-cycle pentagram gives an optimal cut almost
surely. [OD14, Example 11.73]

**Proof sketch.** The angle formula gives expected cut four fifths, the maximum
possible cut value. A bounded random variable attaining its upper bound in
expectation equals that bound almost surely. -/
theorem fiveCycle_rounding_optimal :
    ∀ᵐ g ∂(Measure.pi fun _ : Fin 5 => standardGaussianMeasure),
      cutValue fiveCycle (gaussianRounding fiveCycleSDP g) = 4 / 5 := (by
    letI : IsProbabilityMeasure standardGaussianMeasure :=
      inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))
    have hspec := fiveCycle_optima
    have hopt : sdpValue fiveCycle fiveCycleSDP = sdpOptimum fiveCycle :=
      hspec.2.2.2.1.trans hspec.2.2.2.2.symm
    have hlow := goemans_williamson fiveCycle hspec.1 (4 * Real.pi / 5)
      (show 4 * Real.pi / 5 ∈ Set.Icc gwAngle Real.pi by
        constructor <;> linarith [gwAngle_lt_three_pi_div_four, Real.pi_pos])
      hspec.2.2.2.2.ge fiveCycleSDP hspec.2.2.1 hopt
    have hdiv : (4 * Real.pi / 5) / Real.pi = (4 : ℝ) / 5 := by field_simp
    rw [hdiv] at hlow
    have heq : (∫ g, cutValue fiveCycle (gaussianRounding fiveCycleSDP g)
        ∂(Measure.pi fun _ : Fin 5 => standardGaussianMeasure)) = 4 / 5 :=
      le_antisymm (fiveCycle_expected_cut_le fiveCycleSDP) hlow
    have hint : Integrable (fun g => cutValue fiveCycle (gaussianRounding fiveCycleSDP g))
        (Measure.pi fun _ : Fin 5 => standardGaussianMeasure) :=
      Integrable.of_integral_ne_zero (by rw [heq]; norm_num)
    apply (integral_eq_iff_of_ae_le hint (integrable_const (4/5 : ℝ))
      (Filter.Eventually.of_forall fun g => fiveCycle_cutValue_le (gaussianRounding fiveCycleSDP g))).1
    simpa using heq
)

end BooleanAnalysis.GaussianSpace.MaxCut
