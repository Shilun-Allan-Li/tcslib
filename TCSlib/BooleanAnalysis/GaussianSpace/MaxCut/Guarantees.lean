/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.Angles
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.GaussianRounding

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Goemans–Williamson rounding guarantees

## Main definitions

The graph objectives and Gaussian rounding maps are defined in `MaxCutDefinitions`.

## Main results

The multiplicative approximation ratio and sharp threshold guarantee.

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

/-- Gaussian rounding achieves the Goemans–Williamson ratio times the SDP value.
[OD14, equations (11.34)–(11.36)]
**Proof sketch.** Bound each angle contribution below by the defining ratio
times its SDP contribution, multiply by nonnegative weights and sum. -/
theorem gaussianRounding_ratio {n : ℕ} (G : WeightedDigraph (Fin n)) (hG : IsValid G)
    (U : Fin n → EuclideanSpace ℝ (Fin n)) (hU : IsSDPAssignment U) :
    gwConstant * sdpValue G U ≤ ∫ g, cutValue G (gaussianRounding U g)
      ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure) := (by
    rw [integral_gaussianRounding G U hU]
    change gwConstant * (∑ v, ∑ w, G.edgeWeight v w *
      ((1 - inner ℝ (U v) (U w)) / 2)) ≤ _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w _
    have hc : inner ℝ (U v) (U w) ∈ Set.Icc (-1 : ℝ) 1 := by
      have h := abs_le.mp (abs_real_inner_le_norm (U v) (U w))
      rw [hU v, hU w] at h
      simpa only [one_mul, neg_mul, mul_one] using h
    have h := gwConstant_mul_one_sub_cos_le
      ⟨Real.arccos_nonneg (inner ℝ (U v) (U w)), Real.arccos_le_pi (inner ℝ (U v) (U w))⟩
    rw [Real.cos_arccos hc.1 hc.2] at h
    calc
      gwConstant * (G.edgeWeight v w * ((1 - inner ℝ (U v) (U w)) / 2)) =
          G.edgeWeight v w * (gwConstant * ((1 - inner ℝ (U v) (U w)) / 2)) := by ring
      _ ≤ G.edgeWeight v w * (Real.arccos (inner ℝ (U v) (U w)) / Real.pi) :=
        mul_le_mul_of_nonneg_left h (hG.1 v w)
)

/-- Sine decreases on the upper half of its positive arc.
[OD14, Thm. 11.72, elementary trigonometry] **Proof sketch.** Reflect both
arguments across π/2 and use monotonicity on the lower half. -/
lemma sin_antitone_upper_half {x y : ℝ}
    (hx : Real.pi / 2 ≤ x) (hy : y ≤ Real.pi) (hxy : x ≤ y) :
    Real.sin y ≤ Real.sin x := by
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi / 2) ≤ Real.pi - y by linarith [Real.pi_pos])
    (show Real.pi - x ≤ Real.pi / 2 by linarith)
    (show Real.pi - y ≤ Real.pi - x by linarith)
  simpa only [Real.sin_pi_sub] using h

/-- A nonnegative stationarity numerator gives a global supporting line
for the angle-versus-SDP curve. [OD14, Thm. 11.72]
**Proof sketch.** For `F(t)=t*sin θ+cos t`, the derivative changes sign at
`π-θ` and `θ`. Hence its minimum on `[0,π]` occurs at zero or θ;
the stationarity hypothesis says the value at θ is smaller. -/
lemma gw_supporting_line_of_stationarity_nonneg {θ t : ℝ}
    (hθ : θ ∈ Set.Icc (Real.pi / 2) Real.pi)
    (hp : 0 ≤ 1 - Real.cos θ - θ * Real.sin θ)
    (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    θ * Real.sin θ + Real.cos θ ≤ t * Real.sin θ + Real.cos t := by
  let F : ℝ → ℝ := fun t => t * Real.sin θ + Real.cos t
  let s := Real.pi - θ
  have hs : s ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by constructor <;> dsimp only [s] <;> linarith [hθ.1, hθ.2]
  have hstheta : s ≤ θ := by dsimp only [s]; linarith [hθ.1]
  have hd (x : ℝ) : HasDerivAt F (Real.sin θ - Real.sin x) x := by
    simpa only [one_mul, sub_eq_add_neg] using
      ((hasDerivAt_id x).mul_const (Real.sin θ)).add (Real.hasDerivAt_cos x)
  have hc : Continuous F := by dsimp only [F]; fun_prop
  have hsin : Real.sin s = Real.sin θ := Real.sin_pi_sub θ
  have hfirst : MonotoneOn F (Set.Icc 0 s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      have h := Real.sin_le_sin_of_le_of_le_pi_div_two
        (show -(Real.pi / 2) ≤ x by linarith [hx.1, Real.pi_pos]) hs.2 hx.2.le
      rw [hsin] at h
      linarith
  have hmiddle : AntitoneOn F (Set.Icc s θ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      by_cases hxhalf : x ≤ Real.pi / 2
      · have h := Real.sin_le_sin_of_le_of_le_pi_div_two
          (show -(Real.pi / 2) ≤ s by linarith [hs.1, Real.pi_pos]) hxhalf hx.1.le
        rw [hsin] at h
        linarith
      · have h := sin_antitone_upper_half (le_of_lt (lt_of_not_ge hxhalf)) hθ.2 hx.2.le
        linarith
  have hlast : MonotoneOn F (Set.Icc θ Real.pi) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      have h := sin_antitone_upper_half hθ.1 hx.2.le hx.1.le
      linarith
  have hend : F θ ≤ F 0 := by dsimp only [F]; rw [Real.cos_zero]; nlinarith
  by_cases hts : t ≤ s
  · exact hend.trans (hfirst ⟨le_rfl, hs.1⟩ ⟨ht.1, hts⟩ ht.1)
  · by_cases htθ : t ≤ θ
    · exact hmiddle ⟨le_of_lt (lt_of_not_ge hts), htθ⟩ ⟨hstheta, le_rfl⟩ htθ
    · exact hlast ⟨le_rfl, hθ.2⟩ ⟨le_of_lt (lt_of_not_ge htθ), ht.2⟩ (le_of_lt (lt_of_not_ge htθ))

/-- Angles above the minimizing GW angle admit the sharp global supporting
line. [OD14, Thm. 11.72] **Proof sketch.** Above the unique stationarity root,
the stationarity numerator is nonnegative, so the global supporting inequality applies. -/
lemma gw_supporting_line {θ t : ℝ}
    (hθ : θ ∈ Set.Icc gwAngle Real.pi) (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    θ * Real.sin θ + Real.cos θ ≤ t * Real.sin θ + Real.cos t := (by
  apply gw_supporting_line_of_stationarity_nonneg
    (show θ ∈ Set.Icc (Real.pi / 2) Real.pi from
      ⟨gwAngle_location.1.le.trans hθ.1, hθ.2⟩) _ ht
  exact gwStationarity_nonneg gwAngle_location
    ((tan_half_eq_iff_gwStationarity_zero gwAngle_spec.1).1 gwAngle_spec.2.1) hθ
)

/-- A normalized weighted collection of angles whose average cosine is at most
`cos θ` has average angle at least θ, above the GW threshold.
[OD14, Thm. 11.72] **Proof sketch.** Sum the global supporting-line inequality
and cancel the strictly positive sine of θ. -/
lemma weighted_angle_threshold {ι : Type*} [Fintype ι]
    (w t : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) Real.pi)
    {θ : ℝ} (hθ : θ ∈ Set.Ico gwAngle Real.pi)
    (hcos : ∑ i, w i * Real.cos (t i) ≤ Real.cos θ) :
    θ ≤ ∑ i, w i * t i := by
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (gw_supporting_line ⟨hθ.1, hθ.2.le⟩ (ht i)) (hw i))
  have hl : (∑ i, w i * (θ * Real.sin θ + Real.cos θ)) =
      θ * Real.sin θ + Real.cos θ := by rw [← Finset.sum_mul, hsum, one_mul]
  have hr : (∑ i, w i * (t i * Real.sin θ + Real.cos (t i))) =
      (∑ i, w i * t i) * Real.sin θ + ∑ i, w i * Real.cos (t i) := by
    simp_rw [mul_add, ← mul_assoc]
    rw [Finset.sum_add_distrib, Finset.sum_mul]
  rw [hl, hr] at hs
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi
    (lt_of_lt_of_le (by linarith [gwAngle_location.1, Real.pi_pos]) hθ.1) hθ.2
  nlinarith

/-- The sharp GW threshold guarantee for angles strictly below π.
[OD14, Thm. 11.72] **Proof sketch.** Regard ordered edges as a finite probability
space. The SDP premise bounds the weighted cosine, the supporting-line estimate
bounds the weighted angle, and the exact rounding formula gives its expectation. -/
lemma goemans_williamson_interior {n : ℕ} (G : WeightedDigraph (Fin n)) (hG : IsValid G)
    (θ : ℝ) (hθ : θ ∈ Set.Ico gwAngle Real.pi)
    (hvalue : (1 - Real.cos θ) / 2 ≤ sdpOptimum G)
    (U : Fin n → EuclideanSpace ℝ (Fin n)) (hU : IsSDPAssignment U)
    (hopt : sdpValue G U = sdpOptimum G) :
    θ / Real.pi ≤ ∫ g, cutValue G (gaussianRounding U g)
      ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure) := (by
  have hc (v w : Fin n) : inner ℝ (U v) (U w) ∈ Set.Icc (-1 : ℝ) 1 := by
    have h := abs_le.mp (abs_real_inner_le_norm (U v) (U w))
    rw [hU v, hU w] at h
    simpa only [one_mul, neg_mul, mul_one] using h
  have hval : sdpValue G U =
      (1 - ∑ v, ∑ w, G.edgeWeight v w * inner ℝ (U v) (U w)) / 2 := by
    change (∑ v, ∑ w, G.edgeWeight v w * ((1 - inner ℝ (U v) (U w)) / 2)) = _
    simp_rw [← mul_div_assoc, ← Finset.sum_div, mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [hG.2.2.1]
  let w : Fin n × Fin n → ℝ := fun p => G.edgeWeight p.1 p.2
  let t : Fin n × Fin n → ℝ := fun p => Real.arccos (inner ℝ (U p.1) (U p.2))
  have hsum : ∑ p, w p = 1 := by simpa only [w, Fintype.sum_prod_type] using hG.2.2.1
  have hcos : ∑ p, w p * Real.cos (t p) ≤ Real.cos θ := by
    simp only [w, t, Fintype.sum_prod_type]
    simp_rw [Real.cos_arccos (hc _ _).1 (hc _ _).2]
    linarith
  have hang := weighted_angle_threshold w t (fun p => hG.1 p.1 p.2) hsum
    (fun p => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩) hθ hcos
  have hint : (∫ g, cutValue G (gaussianRounding U g)
      ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure)) = (∑ p, w p * t p) / Real.pi := by
    rw [integral_gaussianRounding G U hU]
    simp only [w, t, Fintype.sum_prod_type]
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
  rw [hint]
  exact (div_le_div_iff_of_pos_right Real.pi_pos).2 hang
)

/-- At SDP value at least `(1-cos θ)/2`, optimal Gaussian rounding yields
expected cut at least `θ/π`, for `θ ≥ θ*`. [OD14, Thm. 11.72; GW95]

**Proof sketch.** Above the minimizing angle, a global supporting-line
inequality bounds the weighted mean angle by its weighted cosine. Combine it
with the SDP premise and the exact rounding formula. At π, an interior angle
chosen above any alleged smaller expectation gives a contradiction. -/
theorem goemans_williamson {n : ℕ} (G : WeightedDigraph (Fin n)) (hG : IsValid G)
    (θ : ℝ) (hθ : θ ∈ Set.Icc gwAngle Real.pi)
    (hvalue : (1 - Real.cos θ) / 2 ≤ sdpOptimum G)
    (U : Fin n → EuclideanSpace ℝ (Fin n)) (hU : IsSDPAssignment U)
    (hopt : sdpValue G U = sdpOptimum G) :
    θ / Real.pi ≤ ∫ g, cutValue G (gaussianRounding U g)
      ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure) := (by
    let E := ∫ g, cutValue G (gaussianRounding U g)
      ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure)
    change θ / Real.pi ≤ E
    rcases lt_or_eq_of_le hθ.2 with hlt | hpi
    · exact goemans_williamson_interior G hG θ ⟨hθ.1, hlt⟩ hvalue U hU hopt
    · subst θ
      by_contra h
      have hE : E < 1 := by simpa only [div_self Real.pi_ne_zero] using lt_of_not_ge h
      let φ := (max gwAngle (Real.pi * E) + Real.pi) / 2
      have hm : max gwAngle (Real.pi * E) < Real.pi := by
        apply max_lt gwAngle_location.2
        nlinarith [Real.pi_pos]
      have hφ : φ ∈ Set.Ico gwAngle Real.pi := by
        dsimp only [φ]
        constructor
        · have hmax := le_max_left gwAngle (Real.pi * E)
          linarith
        · linarith
      have hφE : E < φ / Real.pi := by
        apply (lt_div_iff₀ Real.pi_pos).2
        have hmax := le_max_right gwAngle (Real.pi * E)
        dsimp only [φ]
        nlinarith
      have hpromise : (1 - Real.cos φ) / 2 ≤ sdpOptimum G := by
        have hbase : 1 ≤ sdpOptimum G := by
          simpa only [Real.cos_pi, sub_neg_eq_add, one_add_one_eq_two, div_self (by norm_num : (2 : ℝ) ≠ 0)] using hvalue
        linarith [Real.neg_one_le_cos φ]
      have hi := goemans_williamson_interior G hG φ hφ hpromise U hU hopt
      exact hφE.not_ge hi
)

end BooleanAnalysis.GaussianSpace.MaxCut
