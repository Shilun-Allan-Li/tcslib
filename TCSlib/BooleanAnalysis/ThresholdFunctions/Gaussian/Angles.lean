/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Continuity bounds for Gaussian angular probabilities

## Main definitions

The inverse sine and inverse cosine functions are reused from Mathlib.

## Main results

The inverse sine is uniformly one-half Hölder on `[-1,1]`, with the coarse
constant `π`. This controls Gaussian quadrant probabilities as their
correlation varies, including at the endpoints.
Relative to an interior base point, its increment is also bounded by
`π` times the input increment divided by the base point's complementary
square-root variance.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §5.2, Sheppard's formula.
-/

open Real

namespace BooleanAnalysis.ThresholdFunctions

/-- For two ordered angles in `[0,π]`, the sine of their half-difference
does not exceed the sine of their half-sum. -/
lemma sin_half_sub_le_sin_half_add {A B : ℝ}
    (hA : A ∈ Set.Icc (0:ℝ) Real.pi) (hB : B ∈ Set.Icc (0:ℝ) Real.pi)
    (hBA : B ≤ A) :
    sin ((A-B)/2) ≤ sin ((A+B)/2) := by
  have hdm : (A-B)/2 ≤ (A+B)/2 := by linarith [hB.1]
  have hdm' : (A-B)/2 ≤ Real.pi-(A+B)/2 := by linarith [hA.2]
  by_cases hm : (A+B)/2 ≤ Real.pi/2
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hA.1,hB.2]) hm hdm
  · rw [← sin_pi_sub ((A+B)/2)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hA.1,hB.2])
      (by linarith) hdm'

/-- An angle in `[0,π]` is at most `π` times the sine of half that angle,
by Jordan's sine inequality. -/
lemma angle_le_pi_mul_sin_half {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) Real.pi) :
    a ≤ Real.pi*sin (a/2) := by
  have h := mul_le_sin (show 0 ≤ a/2 by linarith [ha.1])
    (show a/2 ≤ Real.pi/2 by linarith [ha.2])
  rw [div_mul_eq_mul_div] at h
  have h' := (div_le_iff₀ pi_pos).mp h
  nlinarith


/-- An inverse-cosine increment is controlled by the square root of its input
increment, uniformly up to the endpoints. [OD14, §5.2, angular formulation]

**Proof sketch.** Write the difference of cosines as a product of sines. The
sine of the half-sum of the two angles is at least the sine of their
half-difference. Jordan's sine inequality then bounds the angle difference
squared by `π²` times the input difference. -/
lemma arccos_sub_le_pi_mul_sqrt {x y : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (hxy : x ≤ y) : arccos x - arccos y ≤ Real.pi * sqrt (y - x) := by
  let A := arccos x
  let B := arccos y
  let m := (A + B) / 2
  let d := (A - B) / 2
  have hA0 : 0 ≤ A := arccos_nonneg _
  have hApi : A ≤ Real.pi := arccos_le_pi _
  have hB0 : 0 ≤ B := arccos_nonneg _
  have hBpi : B ≤ Real.pi := arccos_le_pi _
  have hBA : B ≤ A := arccos_le_arccos hxy
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hdpi : d ≤ Real.pi / 2 := by dsimp [d]; linarith
  have hsin : sin d ≤ sin m := sin_half_sub_le_sin_half_add
    ⟨hA0,hApi⟩ ⟨hB0,hBpi⟩ hBA
  have hsd : 0 ≤ sin d := sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith [pi_pos])
  have hprod : 2 * sin m * sin d = y - x := by
    have h := cos_sub_cos A B
    rw [cos_arccos hx.1 hx.2, cos_arccos hy.1 hy.2] at h
    dsimp [m, d]
    linarith
  have hlower : A - B ≤ Real.pi * sin d := angle_le_pi_mul_sin_half
    ⟨by linarith,by linarith⟩
  have hsq : (A - B) ^ 2 ≤ Real.pi ^ 2 * (y - x) := by
    have h₁ : (A - B) ^ 2 ≤ (Real.pi * sin d) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hBA) hlower 2
    have h₂ : (sin d) ^ 2 ≤ y - x := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg Real.pi) (sub_nonneg.mpr h₂)]
  have hr : (Real.pi * sqrt (y - x)) ^ 2 = Real.pi ^ 2 * (y - x) := by
    rw [mul_pow, sq_sqrt (sub_nonneg.mpr hxy)]
  have hp : 0 ≤ Real.pi * sqrt (y - x) := mul_nonneg pi_pos.le (sqrt_nonneg _)
  dsimp [A, B] at hsq
  nlinarith

/-- The inverse sine has a uniform square-root modulus of continuity on its
natural interval. [OD14, §5.2, angular formulation]

**Proof sketch.** Express inverse sine through inverse cosine and order the
arguments, then apply the inverse-cosine increment estimate. -/
lemma abs_arcsin_sub_le_pi_mul_sqrt {x y : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |arcsin x - arcsin y| ≤ Real.pi * sqrt |x - y| := by
  have hordered (a b : ℝ) (ha : a ∈ Set.Icc (-1 : ℝ) 1)
      (hb : b ∈ Set.Icc (-1 : ℝ) 1) (hab : a ≤ b) :
      |arcsin a - arcsin b| ≤ Real.pi * sqrt |a - b| := by
    rw [abs_of_nonpos (sub_nonpos.mpr (arcsin_le_arcsin hab)),
      abs_of_nonpos (sub_nonpos.mpr hab),
      arcsin_eq_pi_div_two_sub_arccos, arcsin_eq_pi_div_two_sub_arccos]
    convert arccos_sub_le_pi_mul_sqrt ha hb hab using 1
    · ring
    · rw [neg_sub]
  rcases le_total x y with hxy | hyx
  · exact hordered x y hx hy hxy
  · simpa only [abs_sub_comm] using hordered y x hy hx hyx

/-- The Gaussian absolute-comparison profile is nonnegative. [OD14, §5.2] -/
lemma gaussian_agreement_profile_nonneg (p : ℝ) :
    0 ≤ 1 / 2 + arcsin (2 * p - 1) / Real.pi := by
  have h := neg_pi_div_two_le_arcsin (2 * p - 1)
  have hdiv : -(1 / 2 : ℝ) ≤ arcsin (2 * p - 1) / Real.pi :=
    (le_div_iff₀ pi_pos).mpr (by nlinarith [h])
  linarith

/-- The Gaussian absolute-comparison profile is at most one. [OD14, §5.2] -/
lemma gaussian_agreement_profile_le_one (p : ℝ) :
    1 / 2 + arcsin (2 * p - 1) / Real.pi ≤ 1 := by
  have h := arcsin_le_pi_div_two (2 * p - 1)
  have hdiv : arcsin (2 * p - 1) / Real.pi ≤ (1 / 2 : ℝ) :=
    (div_le_iff₀ pi_pos).mpr (by nlinarith [h])
  linarith

/-- Near zero, the Gaussian absolute-comparison probability is bounded by
twice the square root of its variance share. [OD14, §5.2]

**Proof sketch.** Compare inverse sine at `2p-1` and at `-1` using its uniform
square-root modulus, then divide by `π`. -/
lemma gaussian_agreement_profile_le_two_sqrt {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 + arcsin (2 * p - 1) / Real.pi ≤ 2 * sqrt p := by
  have h := abs_arcsin_sub_le_pi_mul_sqrt
    (x := 2 * p - 1) (y := -1) (by constructor <;> linarith [hp.1, hp.2])
    (by constructor <;> norm_num)
  rw [arcsin_neg_one, show 2 * p - 1 - (-1) = 2 * p by ring,
    abs_of_nonneg (by linarith [hp.1] : 0 ≤ 2 * p)] at h
  have h₁ : 1 / 2 + arcsin (2 * p - 1) / Real.pi ≤ sqrt (2 * p) := by
    have hh := (le_abs_self (arcsin (2 * p - 1) - (-(Real.pi / 2)))).trans h
    calc
      _ = (arcsin (2 * p - 1) + Real.pi / 2) / Real.pi := by
        field_simp
        ring
      _ ≤ _ := (div_le_iff₀ pi_pos).mpr (by linarith [hh])
  have h₂ : sqrt (2 * p) ≤ 2 * sqrt p := by
    nlinarith [sq_sqrt (by linarith [hp.1] : 0 ≤ 2 * p), sq_sqrt hp.1,
      sqrt_nonneg (2 * p), sqrt_nonneg p]
  exact h₁.trans h₂

/-- Near one, the deficit of the Gaussian absolute-comparison probability is
bounded by twice the square root of the complementary variance share.
[OD14, §5.2] -/
lemma one_sub_gaussian_agreement_profile_le_two_sqrt {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    1 - (1 / 2 + arcsin (2 * p - 1) / Real.pi) ≤ 2 * sqrt (1 - p) := by
  have h := gaussian_agreement_profile_le_two_sqrt
    (p := 1 - p) (by constructor <;> linarith [hp.1, hp.2])
  rw [show 2 * (1 - p) - 1 = -(2 * p - 1) by ring, arcsin_neg, neg_div] at h
  linarith

/-- For two angles in `[0,π]`, the sine of either endpoint is at most
twice the sine of their half-sum.

**Proof sketch.** Expand the sine of the half-sum plus or minus the
half-difference. Bound the cosine factors by one and the sine of the
half-difference by that of the half-sum. -/
private lemma sin_endpoints_le_two_sin_half_add {A B : ℝ}
    (hA : A ∈ Set.Icc (0:ℝ) Real.pi) (hB : B ∈ Set.Icc (0:ℝ) Real.pi)
    (hBA : B ≤ A) :
    sin A ≤ 2*sin ((A+B)/2) ∧ sin B ≤ 2*sin ((A+B)/2) := by
  let m := (A+B)/2
  let d := (A-B)/2
  have hd0 : 0 ≤ d := by dsimp only [d]; linarith
  have hdpi : d ≤ Real.pi := by dsimp only [d]; linarith [hA.2,hB.1,pi_pos]
  have hsd : 0 ≤ sin d := sin_nonneg_of_nonneg_of_le_pi hd0 hdpi
  have hsin : sin d ≤ sin m := sin_half_sub_le_sin_half_add hA hB hBA
  have hsm : 0 ≤ sin m := hsd.trans hsin
  have hm : sin m*cos d ≤ sin m := mul_le_of_le_one_right hsm (cos_le_one d)
  have hd : cos m*sin d ≤ sin d := mul_le_of_le_one_left hsd (cos_le_one m)
  have hd' : -(sin d) ≤ cos m*sin d := by
    simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right (neg_one_le_cos m) hsd
  have hsinA : sin A = sin m*cos d+cos m*sin d := by
    rw [← sin_add]
    congr 1
    dsimp only [m,d]
    ring
  have hsinB : sin B = sin m*cos d-cos m*sin d := by
    rw [← sin_sub]
    congr 1
    dsimp only [m,d]
    ring
  constructor <;> change _ ≤ 2*sin m <;> linarith

/-- The difference of two ordered angles in `[0,π]`, weighted by the sine
of either endpoint, is at most `π` times their reversed cosine difference.

**Proof sketch.** Bound each endpoint sine by twice the half-sum sine.
Jordan's inequality bounds the angle difference by `π` times the
half-difference sine. The cosine subtraction formula combines the factors. -/
private lemma angle_sub_mul_endpoint_sines_le {A B : ℝ}
    (hA : A ∈ Set.Icc (0:ℝ) Real.pi) (hB : B ∈ Set.Icc (0:ℝ) Real.pi)
    (hBA : B ≤ A) :
    (A-B)*sin A ≤ Real.pi*(cos B-cos A) ∧
    (A-B)*sin B ≤ Real.pi*(cos B-cos A) := by
  let m := (A+B)/2
  let d := (A-B)/2
  have hsin := sin_half_sub_le_sin_half_add hA hB hBA
  have hsd : 0 ≤ sin d :=
    sin_nonneg_of_nonneg_of_le_pi (by dsimp only [d]; linarith)
      (by dsimp only [d]; linarith [hA.2,hB.1,pi_pos])
  have hsm : 0 ≤ sin m := hsd.trans hsin
  have hends := sin_endpoints_le_two_sin_half_add hA hB hBA
  have hlower : A-B ≤ Real.pi*sin d :=
    angle_le_pi_mul_sin_half ⟨by linarith,by linarith [hA.2,hB.1]⟩
  have hprod : 2*sin m*sin d = cos B-cos A := by
    have h := cos_sub_cos A B
    dsimp only [m,d]
    linarith
  have hgeneral (s : ℝ) (hs : s ≤ 2*sin m) :
      (A-B)*s ≤ Real.pi*(cos B-cos A) := by
    calc
      _ ≤ (A-B)*(2*sin m) := mul_le_mul_of_nonneg_left hs (by linarith)
      _ ≤ (Real.pi*sin d)*(2*sin m) :=
        mul_le_mul_of_nonneg_right hlower (by positivity)
      _ = _ := by rw [← hprod]; ring
  exact ⟨hgeneral _ hends.1,hgeneral _ hends.2⟩

/-- An inverse-cosine increment multiplied by the sine of the angle at
either selected base argument is bounded by `π` times its input increment.
[OD14, §5.2, angular formulation]

**Proof sketch.** Order the arguments and apply the corresponding
endpoint-weighted angle estimate to their inverse cosines. -/
lemma abs_arccos_sub_mul_sin_le_pi_mul_abs_sub {x r : ℝ}
    (hx : x ∈ Set.Icc (-1:ℝ) 1) (hr : r ∈ Set.Icc (-1:ℝ) 1) :
    |arccos x-arccos r| *sin (arccos r) ≤ Real.pi* |x-r| := by
  have hA : arccos x ∈ Set.Icc (0:ℝ) Real.pi := ⟨arccos_nonneg _,arccos_le_pi _⟩
  have hB : arccos r ∈ Set.Icc (0:ℝ) Real.pi := ⟨arccos_nonneg _,arccos_le_pi _⟩
  rcases le_total x r with hxr | hrx
  · have h := (angle_sub_mul_endpoint_sines_le hA hB (arccos_le_arccos hxr)).2
    rw [cos_arccos hx.1 hx.2,cos_arccos hr.1 hr.2] at h
    rw [abs_of_nonneg (sub_nonneg.mpr (arccos_le_arccos hxr)),abs_of_nonpos (sub_nonpos.mpr hxr)]
    exact h.trans_eq (by ring)
  · have h := (angle_sub_mul_endpoint_sines_le hB hA (arccos_le_arccos hrx)).1
    rw [cos_arccos hx.1 hx.2,cos_arccos hr.1 hr.2] at h
    rw [abs_of_nonpos (sub_nonpos.mpr (arccos_le_arccos hrx)),abs_of_nonneg (sub_nonneg.mpr hrx)]
    convert h using 1
    ring

/-- Relative to an interior base point `r`, inverse sine has the global
increment bound `π |x-r| / sqrt(1-r²)` for every `x ∈ [-1,1]`.
[OD14, §5.2, angular formulation], with an explicit coarse constant.

**Proof sketch.** Rewrite the inverse-sine increment as an inverse-cosine
increment. Its endpoint sine is `sqrt(1-r²)`; divide the weighted angular
estimate by this positive quantity. -/
lemma abs_arcsin_sub_le_pi_mul_abs_sub_div_sqrt {x r : ℝ}
    (hx : x ∈ Set.Icc (-1:ℝ) 1) (hr : |r| < 1) :
    |arcsin x-arcsin r| ≤ Real.pi* |x-r|/sqrt (1-r^2) := by
  have hrange : r ∈ Set.Icc (-1:ℝ) 1 := ⟨(abs_lt.mp hr).1.le,(abs_lt.mp hr).2.le⟩
  have h := abs_arccos_sub_mul_sin_le_pi_mul_abs_sub hx hrange
  rw [sin_arccos] at h
  have habs : |arcsin x-arcsin r| = |arccos x-arccos r| := by
    rw [arcsin_eq_pi_div_two_sub_arccos,arcsin_eq_pi_div_two_sub_arccos]
    have he : Real.pi/2-arccos x-(Real.pi/2-arccos r) = -(arccos x-arccos r) := by ring
    rw [he,abs_neg]
  rw [habs]
  exact (le_div_iff₀ (sqrt_pos.mpr (by nlinarith [(abs_lt.mp hr).1,(abs_lt.mp hr).2]))).mpr h

end BooleanAnalysis.ThresholdFunctions
