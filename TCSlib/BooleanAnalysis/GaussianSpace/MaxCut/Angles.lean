/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.MaxCutDefinitions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Pi.Bounds

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# The Goemans–Williamson minimizing angle

## Main definitions

The graph objectives and Gaussian rounding maps are defined in `MaxCutDefinitions`.

## Main results

The unique minimizing angle, its location, and the attained approximation ratio.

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

/-- The stationarity numerator for the Goemans–Williamson angle ratio decreases
up to π/2 and increases from π/2 to π. [OD14, §11.7, (11.36)]

**Proof sketch.** Its derivative is minus the angle times its cosine, so its
sign changes from negative to positive at π/2. -/
lemma gwStationarity_shape :
    StrictAntiOn (fun θ : ℝ => 1 - Real.cos θ - θ * Real.sin θ)
      (Set.Icc 0 (Real.pi / 2)) ∧
    StrictMonoOn (fun θ : ℝ => 1 - Real.cos θ - θ * Real.sin θ)
      (Set.Icc (Real.pi / 2) Real.pi) := by
  let p : ℝ → ℝ := fun θ => 1 - Real.cos θ - θ * Real.sin θ
  have hd (θ : ℝ) : HasDerivAt p (-θ * Real.cos θ) θ := by
    convert ((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).sub
      ((hasDerivAt_id θ).mul (Real.hasDerivAt_sin θ)) using 1
    simp only [id_eq]
    ring
  have hc : Continuous p := by dsimp only [p]; fun_prop
  have hanti : StrictAntiOn p (Set.Icc 0 (Real.pi / 2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
    intro θ hθ
    rw [interior_Icc] at hθ
    rw [(hd θ).deriv]
    have hp := Real.cos_pos_of_mem_Ioo (show θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) by
      constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos])
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hθ.1) hp
  have hmono : StrictMonoOn p (Set.Icc (Real.pi / 2) Real.pi) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    intro θ hθ
    rw [interior_Icc] at hθ
    rw [(hd θ).deriv]
    have hp := Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1
      (show θ < Real.pi + Real.pi / 2 by linarith [hθ.2, Real.pi_pos])
    exact mul_pos_of_neg_of_neg (by linarith [hθ.1, Real.pi_pos]) hp
  exact ⟨hanti, hmono⟩

/-- The positive half-angle tangent equation is equivalent to vanishing of
the angle-ratio stationarity numerator. [OD14, §11.7, (11.36)]

**Proof sketch.** Apply the double-angle identities and cancel the positive
sine and cosine of the half-angle. -/
lemma tan_half_eq_iff_gwStationarity_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    Real.tan (θ / 2) = θ ↔ 1 - Real.cos θ - θ * Real.sin θ = 0 := by
  rcases hθ with ⟨hpos, hpi⟩
  have hs : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have heq : 1 - Real.cos θ - θ * Real.sin θ =
      2 * Real.sin (θ / 2) * (Real.sin (θ / 2) - θ * Real.cos (θ / 2)) := by
    have hsin := Real.sin_two_mul (θ / 2)
    have hcos := Real.cos_two_mul (θ / 2)
    have hnorm := Real.sin_sq_add_cos_sq (θ / 2)
    have ht : 2 * (θ / 2) = θ := by ring
    rw [ht] at hsin hcos
    rw [hsin, hcos]
    nlinarith
  rw [Real.tan_eq_sin_div_cos, div_eq_iff hc.ne', heq, mul_eq_zero]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, hs.ne', or_self, false_or,
    sub_eq_zero]

/-- The angle ratio has exactly one positive stationary angle, lying between
π/2 and π. [OD14, Thm. 11.72, analytic minimization]

**Proof sketch.** The stationarity numerator starts at zero and decreases
strictly to π/2, then increases strictly to its positive value at π.
The intermediate value theorem supplies its sole positive zero. -/
lemma existsUnique_gwRoot :
    ∃ θ ∈ Set.Ioo (Real.pi / 2) Real.pi,
      1 - Real.cos θ - θ * Real.sin θ = 0 ∧
      ∀ φ ∈ Set.Ioo 0 Real.pi, 1 - Real.cos φ - φ * Real.sin φ = 0 → φ = θ := (by
  let p : ℝ → ℝ := fun θ => 1 - Real.cos θ - θ * Real.sin θ
  have hc : Continuous p := by dsimp only [p]; fun_prop
  have hanti : StrictAntiOn p (Set.Icc 0 (Real.pi / 2)) := gwStationarity_shape.1
  have hmono : StrictMonoOn p (Set.Icc (Real.pi / 2) Real.pi) := gwStationarity_shape.2
  have hp0 : p 0 = 0 := by simp [p]
  have hphalf : p (Real.pi / 2) < 0 := by
    have h := hanti (show (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) by
      constructor <;> linarith [Real.pi_pos])
      (show Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) by
        constructor <;> linarith [Real.pi_pos])
      (show (0 : ℝ) < Real.pi / 2 by linarith [Real.pi_pos])
    rwa [hp0] at h
  have hppi : p Real.pi = 2 := by norm_num [p]
  obtain ⟨θ, hθ, heq⟩ := intermediate_value_Icc
    (show Real.pi / 2 ≤ Real.pi by linarith [Real.pi_pos]) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (p (Real.pi / 2)) (p Real.pi) by
      exact ⟨hphalf.le, by rw [hppi]; norm_num⟩)
  have hθhalf : Real.pi / 2 < θ := by
    by_contra hn
    have hθeq : θ = Real.pi / 2 := le_antisymm (le_of_not_gt hn) hθ.1
    rw [hθeq] at heq
    linarith
  have hθpi : θ < Real.pi := by
    by_contra hn
    have hθeq : θ = Real.pi := le_antisymm hθ.2 (le_of_not_gt hn)
    rw [hθeq, hppi] at heq
    norm_num at heq
  refine ⟨θ, ⟨hθhalf, hθpi⟩, heq, ?_⟩
  rintro y hy hyroot
  have hyhalf : Real.pi / 2 < y := by
    by_contra hn
    have hneg := hanti
      (show (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) by constructor <;> linarith [Real.pi_pos])
      (show y ∈ Set.Icc 0 (Real.pi / 2) from ⟨hy.1.le, le_of_not_gt hn⟩) hy.1
    rw [hp0] at hneg
    exact (ne_of_lt hneg) hyroot
  apply hmono.injOn ⟨hyhalf.le, hy.2.le⟩ hθ
  exact hyroot.trans heq.symm
)

/-- The minimizing angle is the unique positive solution of its tangent equation.
[OD14, Thm. 11.72] **Proof sketch.** The stationarity numerator has derivative minus the angle
times its cosine, hence exactly one positive zero. The half-angle identity
turns this zero into the tangent equation, and its root set is a singleton. -/
theorem gwAngle_spec :
    gwAngle ∈ Set.Ioo (0 : ℝ) Real.pi ∧ Real.tan (gwAngle / 2) = gwAngle ∧
      ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, Real.tan (θ / 2) = θ → θ = gwAngle := (by
  obtain ⟨θ, hθ, hroot, huniq⟩ := existsUnique_gwRoot
  have hθmem : θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have htan : Real.tan (θ / 2) = θ :=
    (tan_half_eq_iff_gwStationarity_zero hθmem).2 hroot
  have hset : {φ : ℝ | φ ∈ Set.Ioo (0 : ℝ) Real.pi ∧ Real.tan (φ / 2) = φ} = {θ} := by
    ext φ
    constructor
    · rintro ⟨hφ, hφtan⟩
      exact Set.mem_singleton_iff.mpr (huniq φ hφ
        ((tan_half_eq_iff_gwStationarity_zero hφ).1 hφtan))
    · intro hφ
      rcases Set.mem_singleton_iff.mp hφ with rfl
      exact ⟨hθmem, htan⟩
  have hangle : gwAngle = θ := by
    change sInf _ = θ
    rw [hset, csInf_singleton]
  rw [hangle]
  refine ⟨hθmem, htan, ?_⟩
  intro φ hφ hφtan
  exact huniq φ hφ ((tan_half_eq_iff_gwStationarity_zero hφ).1 hφtan)
)

/-- The minimizing angle lies strictly between π/2 and π.
[OD14, Thm. 11.72] **Proof sketch.** Identify the unique stationary root with
the angle characterized by its tangent equation. -/
lemma gwAngle_location : gwAngle ∈ Set.Ioo (Real.pi / 2) Real.pi := by
  obtain ⟨a, ha, hroot, _⟩ := existsUnique_gwRoot
  have ha0 : a ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩
  have heq := gwAngle_spec.2.2 a ha0 ((tan_half_eq_iff_gwStationarity_zero ha0).mpr hroot)
  simpa only [heq] using ha

/-- The angle-ratio denominator is positive on the positive angle domain.
[OD14, (11.36)] **Proof sketch.** Cosine strictly decreases from one on `[0,π]`. -/
lemma gwRatio_denominator_pos {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) Real.pi) :
    0 < 1 - Real.cos θ := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (show (0 : ℝ) ≤ 0 by norm_num) hθ.2 hθ.1
  rw [Real.cos_zero] at h
  linarith

/-- The derivative of the Goemans–Williamson angle ratio has the stationarity
numerator. [OD14, Thm. 11.72] **Proof sketch.** Apply the quotient rule and simplify. -/
lemma hasDerivAt_gwRatio {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) Real.pi) :
    HasDerivAt (fun θ : ℝ => (θ / Real.pi) / ((1 - Real.cos θ) / 2))
      (2 * (1 - Real.cos θ - θ * Real.sin θ) /
        (Real.pi * (1 - Real.cos θ) ^ 2)) θ := by
  have hd := gwRatio_denominator_pos hθ
  convert ((hasDerivAt_id θ).div_const Real.pi).div
    (((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).div_const 2)
    (show (1 - Real.cos θ) / 2 ≠ 0 by positivity) using 1
  simp only [id_eq, Pi.sub_apply]
  field_simp [hd.ne']
  ring

/-- The stationarity numerator is nonpositive before its positive root.
[OD14, Thm. 11.72] **Proof sketch.** Below π/2 compare with its value at zero;
above π/2 compare with its value at the root using the two monotonicity intervals. -/
lemma gwStationarity_nonpos {a θ : ℝ} (ha : a ∈ Set.Ioo (Real.pi / 2) Real.pi)
    (hroot : 1 - Real.cos a - a * Real.sin a = 0)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) a) : 1 - Real.cos θ - θ * Real.sin θ ≤ 0 := by
  by_cases hhalf : θ ≤ Real.pi / 2
  · have h := gwStationarity_shape.1
      (show (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) by constructor <;> linarith [Real.pi_pos])
      (show θ ∈ Set.Icc 0 (Real.pi / 2) from ⟨hθ.1.le, hhalf⟩) hθ.1
    simpa using h.le
  · have h := gwStationarity_shape.2.monotoneOn
      (show θ ∈ Set.Icc (Real.pi / 2) Real.pi by constructor <;> linarith [hθ.2, ha.2])
      (show a ∈ Set.Icc (Real.pi / 2) Real.pi from ⟨ha.1.le, ha.2.le⟩) hθ.2
    rwa [hroot] at h

/-- The stationarity numerator is nonnegative after its positive root.
[OD14, Thm. 11.72] **Proof sketch.** Use monotonicity on `[π/2,π]`. -/
lemma gwStationarity_nonneg {a θ : ℝ} (ha : a ∈ Set.Ioo (Real.pi / 2) Real.pi)
    (hroot : 1 - Real.cos a - a * Real.sin a = 0)
    (hθ : θ ∈ Set.Icc a Real.pi) : 0 ≤ 1 - Real.cos θ - θ * Real.sin θ := by
  have h := gwStationarity_shape.2.monotoneOn
    (show a ∈ Set.Icc (Real.pi / 2) Real.pi from ⟨ha.1.le, ha.2.le⟩)
    (show θ ∈ Set.Icc (Real.pi / 2) Real.pi by constructor <;> linarith [hθ.1, hθ.2, ha.1])
    hθ.1
  rwa [hroot] at h

/-- The unique positive stationarity root globally minimizes the angle ratio.
[OD14, (11.36), Thm. 11.72] **Proof sketch.** The quotient derivative has the sign
of the stationarity numerator. The mean value theorem makes the ratio decrease
before the root and increase afterward. -/
lemma gwRatio_minimized_at_root {a : ℝ} (ha : a ∈ Set.Ioo (Real.pi / 2) Real.pi)
    (hroot : 1 - Real.cos a - a * Real.sin a = 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) Real.pi) :
    (a / Real.pi) / ((1 - Real.cos a) / 2) ≤
      (θ / Real.pi) / ((1 - Real.cos θ) / 2) := (by
  let R : ℝ → ℝ := fun θ => (θ / Real.pi) / ((1 - Real.cos θ) / 2)
  have ha0 : 0 < a := by linarith [ha.1, Real.pi_pos]
  have hdiff (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) Real.pi) : DifferentiableAt ℝ R x :=
    (hasDerivAt_gwRatio hx).differentiableAt
  by_cases hle : θ ≤ a
  · have hanti : AntitoneOn R (Set.Icc θ a) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · intro x hx
        exact (hdiff x ⟨lt_of_lt_of_le hθ.1 hx.1, le_trans hx.2 ha.2.le⟩).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hdiff x ⟨lt_trans hθ.1 hx.1, le_trans hx.2.le ha.2.le⟩).differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hasDerivAt_gwRatio ⟨lt_trans hθ.1 hx.1, le_trans hx.2.le ha.2.le⟩).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
            (gwStationarity_nonpos ha hroot ⟨lt_trans hθ.1 hx.1, hx.2.le⟩)) (by positivity)
    exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  · have hle' : a ≤ θ := le_of_lt (lt_of_not_ge hle)
    have hmono : MonotoneOn R (Set.Icc a θ) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro x hx
        exact (hdiff x ⟨lt_of_lt_of_le ha0 hx.1, le_trans hx.2 hθ.2⟩).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hdiff x ⟨lt_trans ha0 hx.1, le_trans hx.2.le hθ.2⟩).differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hasDerivAt_gwRatio ⟨lt_trans ha0 hx.1, le_trans hx.2.le hθ.2⟩).deriv]
        exact div_nonneg
          (mul_nonneg (by norm_num)
            (gwStationarity_nonneg ha hroot ⟨hx.1.le, le_trans hx.2.le hθ.2⟩)) (by positivity)
    exact hmono ⟨le_rfl, hle'⟩ ⟨hle', le_rfl⟩ hle'
)

/-- The ratio infimum is attained at the distinguished angle.
[OD14, equation (11.36); Thm. 11.72]
**Proof sketch.** The quotient derivative has the sign of the stationarity
numerator. Thus the ratio decreases to the unique positive root and increases
afterward, so this member of the defining set is its infimum. -/
theorem gwConstant_eq :
    gwConstant = (gwAngle / Real.pi) / ((1 - Real.cos gwAngle) / 2) := (by
    change sInf _ = _
    apply IsLeast.csInf_eq
    constructor
    · exact ⟨gwAngle, ⟨gwAngle_spec.1.1, gwAngle_spec.1.2.le⟩, rfl⟩
    · rintro c ⟨θ, hθ, rfl⟩
      exact gwRatio_minimized_at_root gwAngle_location
        ((tan_half_eq_iff_gwStationarity_zero gwAngle_spec.1).1 gwAngle_spec.2.1) hθ
)

/-- Every angle dominates its semidefinite contribution times the GW constant.
[OD14, (11.36)] **Proof sketch.** The zero angle is immediate; for a positive
angle multiply the minimum-ratio inequality by its positive denominator. -/
lemma gwConstant_mul_one_sub_cos_le {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    gwConstant * ((1 - Real.cos θ) / 2) ≤ θ / Real.pi := (by
  by_cases hzero : θ = 0
  · subst θ
    simp only [Real.cos_zero, sub_self, zero_div, mul_zero, le_refl]
  · have hpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hzero)
    have hd : 0 < (1 - Real.cos θ) / 2 :=
      div_pos (gwRatio_denominator_pos ⟨hpos, hθ.2⟩) (by norm_num)
    have hmin := gwRatio_minimized_at_root gwAngle_location
      ((tan_half_eq_iff_gwStationarity_zero gwAngle_spec.1).1 gwAngle_spec.2.1) ⟨hpos, hθ.2⟩
    rw [← gwConstant_eq] at hmin
    exact (le_div_iff₀ hd).mp hmin
  
)

/-- The minimizing angle is less than three quarters of π.
[OD14, Thm. 11.72, auxiliary bound]

**Proof sketch.** At this angle the stationarity numerator is positive:
use π < 16/5 and √2 < 10/7 in its explicit trigonometric value.
Monotonicity above π/2 places the root strictly to its left. -/
lemma gwAngle_lt_three_pi_div_four : gwAngle < 3 * Real.pi / 4 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsbound : Real.sqrt 2 < 10 / 7 := by nlinarith
  have hpi : Real.pi < 16 / 5 := by linarith [Real.pi_lt_d2]
  have hnum : 0 < 1 - Real.cos (3 * Real.pi / 4) -
      (3 * Real.pi / 4) * Real.sin (3 * Real.pi / 4) := by
    have hc : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_four]
    have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_four]
    rw [hc, hsin]
    nlinarith [mul_lt_mul_of_pos_right hpi hs]
  have hroot := (tan_half_eq_iff_gwStationarity_zero gwAngle_spec.1).mp gwAngle_spec.2.1
  by_contra h
  have hle := gwStationarity_shape.2.monotoneOn
    (show 3 * Real.pi / 4 ∈ Set.Icc (Real.pi / 2) Real.pi by
      constructor <;> linarith [Real.pi_pos])
    ⟨gwAngle_location.1.le, gwAngle_location.2.le⟩ (le_of_not_gt h)
  linarith

end BooleanAnalysis.GaussianSpace.MaxCut
