/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.Hypercontractivity.Cube.General.TwoPoint

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# General cube hypercontractivity

This is one stage of the forward hypercontractivity proof on the uniform Boolean cube.

## Main definitions

Shared definitions are imported; local technical helpers accompany their proofs.

## Main results

* `low_norms_hypercontractivity`.
* `high_norms_hypercontractivity`.
* `general_one_function_hypercontractivity`.
* `general_two_function_hypercontractivity`.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014, §§9.3–10.1.
-/

open BooleanAnalysis MeasureTheory Set Filter ProbabilityTheory Real
open scoped BigOperators ENNReal Classical

namespace BooleanAnalysis.Hypercontractivity

variable {n : ℕ}

/--
**Low Norms Hypercontractivity.**
For `1 < p ≤ u ≤ 2` and `ρ = √((p-1)/(u-1))`:
  `(𝔼[|T_ρ f|^u])^{1/u} ≤ (𝔼[|f|^p])^{1/p}`
**Source:** [OD14, §10.1].

**Proof sketch.** Combine the one-bit bound with Hölder at the conjugate exponent of
the output norm. Tensorize the resulting pairing bound and use a Hölder extremizer to
recover the output norm.
-/
theorem low_norms_hypercontractivity {n : ℕ}
    (p u : ℝ) (hp : 1 < p) (hpu : p ≤ u) (hu : u ≤ 2)
    (f : BooleanFunc n) :
    (expect (fun x => |noiseOp (Real.sqrt ((p - 1) / (u - 1))) f x| ^ u)) ^ (1 / u) ≤
    (expect (fun x => |f x| ^ p)) ^ (1 / p) := by
  let ρ := Real.sqrt ((p - 1) / (u - 1))
  have hu1 : 1 < u := hp.trans_le hpu
  have hu_sub := sub_pos.mpr hu1
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ ≤ 1 := Interpolation.sqrt_div_le_one
    (sub_nonneg.mpr hp.le) hu_sub (sub_le_sub_right hpu 1)
  have hc : Real.HolderConjugate u (u / (u - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hu1).mpr rfl
  have hinv : 1 / (u / (u - 1)) = (u - 1) / u := by field_simp
  -- Hölder converts the one-bit estimate to the pairing used in tensorization.
  have hbase (a b : BooleanFunc 1) :
      innerProduct a (noiseOp ρ b) ≤
        (expect (fun x => |a x| ^ (u / (u - 1)))) ^ (1 / (u / (u - 1))) *
        (expect (fun x => |b x| ^ p)) ^ (1 / p) := by
    have h := holder_ineq_bool u hu1 (noiseOp ρ b) a
    rw [innerProduct_comm, mul_comm, ← hinv] at h
    exact h.trans (mul_le_mul_of_nonneg_left (low_norms_one_bit p u hp hpu hu b)
      (Real.rpow_nonneg (expect_rpow_abs_nonneg _ _) _))
  obtain ⟨g, hg, hpair⟩ := holder_sharpness hc.symm (noiseOp ρ f)
  exact hpair.trans <|
    (hypercontractivity_induction _ p hc.symm.lt.le hp.le ρ hρ0 hρ1 hbase g f).trans <|
      mul_le_of_le_one_left (Real.rpow_nonneg (expect_rpow_abs_nonneg _ _) _) hg

/-- At any exponent at least one, the norm of the noised function is nondecreasing
in the nonnegative correlation. -/
private lemma noise_rpow_expect_mono (u : ℝ) (hu : 1 ≤ u) {ρ ρ₀ : ℝ}
    (hρ : 0 ≤ ρ) (hle : ρ ≤ ρ₀) (f : BooleanFunc n) :
    (expect (fun x => |noiseOp ρ f x| ^ u)) ^ (1 / u) ≤
      (expect (fun x => |noiseOp ρ₀ f x| ^ u)) ^ (1 / u) := by
  rcases (hρ.trans hle).eq_or_lt with hzero | hpos
  · have heq : ρ = ρ₀ := le_antisymm hle (by simpa only [← hzero] using hρ)
    rw [heq]
  · calc
      _ = (expect (fun x => |noiseOp (ρ / ρ₀) (noiseOp ρ₀ f) x| ^ u)) ^ (1 / u) := by
        rw [noiseOp_compose, div_mul_cancel₀ _ hpos.ne']
      _ ≤ _ := trivial_contractivity u hu (ρ / ρ₀)
        (div_nonneg hρ hpos.le) ((div_le_one hpos).2 hle) (noiseOp ρ₀ f)

/--
**High Norms Hypercontractivity.**
For `2 ≤ p ≤ u` and `ρ ≤ √((p-1)/(u-1))`:
  `(𝔼[|T_ρ f|^u])^{1/u} ≤ (𝔼[|f|^p])^{1/p}`
Proof by duality: translating to the Hölder-conjugate exponents `u' ≤ p' ≤ 2`
and applying the low-norms case.
**Source:** [OD14, §10.1; Prop. 10.4].

**Proof sketch.** Pass to conjugate exponents u′ ≤ p′ ≤ 2, for which the sharp correlation is
unchanged. Apply the low-exponent estimate and operator duality. Obtain smaller correlations by
composing with same-exponent contraction.
-/
theorem high_norms_hypercontractivity {n : ℕ}
    (p u : ℝ) (hp : 2 ≤ p) (hpu : p ≤ u)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (_hρ1 : ρ ≤ 1)
    (hρ_bound : ρ ≤ Real.sqrt ((p - 1) / (u - 1)))
    (f : BooleanFunc n) :
    (expect (fun x => |noiseOp ρ f x| ^ u)) ^ (1 / u) ≤
    (expect (fun x => |f x| ^ p)) ^ (1 / p) := by
  set p' := p / (p - 1) with hp'_def
  set u' := u / (u - 1) with hu'_def
  have hu1 : 1 < u := by linarith
  have hp_sub : 0 < p - 1 := by linarith
  have hu_sub : 0 < u - 1 := by linarith
  have hp'_gt1 : 1 < p' := by rw [hp'_def, lt_div_iff₀ hp_sub]; linarith
  have hp'_le2 : p' ≤ 2 := by rw [hp'_def, div_le_iff₀ hp_sub]; linarith
  have hu'_gt1 : 1 < u' := by rw [hu'_def, lt_div_iff₀ hu_sub]; linarith
  have hu'_le_p' : u' ≤ p' := by
    rw [hu'_def, hp'_def, div_le_div_iff₀ hu_sub hp_sub]; nlinarith
  have h_conj_param : (p - 1) / (u - 1) = (u' - 1) / (p' - 1) := by
    rw [hp'_def, hu'_def]; field_simp; ring
  set ρ₀ := Real.sqrt ((p - 1) / (u - 1))
  have hρ₀0 : 0 ≤ ρ₀ := Real.sqrt_nonneg _
  have hρ₀1 : ρ₀ ≤ 1 := Interpolation.sqrt_div_le_one hp_sub.le hu_sub (by linarith)
  -- Low norms: ‖T_{ρ₀}‖_{u'→p'} ≤ 1
  have h_low : ∀ g : BooleanFunc n,
      (expect (fun x => |noiseOp ρ₀ g x| ^ p')) ^ (1 / p') ≤
      (expect (fun x => |g x| ^ u')) ^ (1 / u') := by
    intro g
    rw [show ρ₀ = Real.sqrt ((u' - 1) / (p' - 1)) from by rw [← h_conj_param]]
    exact low_norms_hypercontractivity u' p' hu'_gt1 hu'_le_p' hp'_le2 g
  -- Duality
  have h_dual := (noise_op_norm_dual u' p' hu'_gt1 hp'_gt1 ρ₀ hρ₀0 hρ₀1).mp h_low
  have h_ρ₀_result : (expect (fun x => |noiseOp ρ₀ f x| ^ u)) ^ (1 / u) ≤
      (expect (fun x => |f x| ^ p)) ^ (1 / p) := by
    have h := h_dual f
    have hp'_conj : p' / (p' - 1) = p := by rw [hp'_def]; field_simp; ring
    have hu'_conj : u' / (u' - 1) = u := by rw [hu'_def]; field_simp; ring
    have hp'_exp : (p' - 1) / p' = 1 / p := by rw [hp'_def]; field_simp; ring
    have hu'_exp : (u' - 1) / u' = 1 / u := by rw [hu'_def]; field_simp; ring
    rw [hp'_conj, hu'_conj, hp'_exp, hu'_exp] at h
    exact h
  exact (noise_rpow_expect_mono u hu1.le hρ0 hρ_bound f).trans h_ρ₀_result

/-! ## General One-Function Hypercontractivity -/

/-
**General One-Function Hypercontractivity Theorem.**
For `1 ≤ p ≤ u` with `u > 1` and `ρ ≤ √((p-1)/(u-1))`:
  `(𝔼[|T_ρ f|^u])^{1/u} ≤ (𝔼[|f|^p])^{1/p}`

Combines the three cases:
- Bridging: `1 ≤ p ≤ 2 ≤ u`
- Low norms: `1 < p ≤ u ≤ 2`
- High norms: `2 ≤ p ≤ u`
-/
/-- Cube noise contracts the `p` norm to the `u` norm for finite `1 ≤ p ≤ u`, `u > 1`,
and `0 ≤ ρ ≤ √((p-1)/(u-1))`.
This is the finite-exponent specialization of the source's Hypercontractivity Theorem.
The source's infinite-exponent endpoints are not represented here; the finite `p = u = 1`
case is covered separately by `trivial_contractivity`.

**Source:** [OD14, §10.1; Prop. 10.4].

**Proof sketch.** Separate the exponent ranges below, across, and above two and use the low-
exponent, bridging, or high-exponent estimate. Obtain smaller correlations by noise composition
and same-exponent contraction. For p = 1 below the bridging range, correlation vanishes and the
expectation triangle inequality applies.
-/
theorem general_one_function_hypercontractivity {n : ℕ}
    (p u : ℝ) (hp : 1 ≤ p) (hpu : p ≤ u) (hu1 : 1 < u)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ_bound : ρ ≤ Real.sqrt ((p - 1) / (u - 1)))
    (f : BooleanFunc n) :
    (expect (fun x => |noiseOp ρ f x| ^ u)) ^ (1 / u) ≤
    (expect (fun x => |f x| ^ p)) ^ (1 / p) := by
  by_cases hp2 : p ≤ 2
  · by_cases hu2 : 2 ≤ u
    · exact (noise_rpow_expect_mono u hu1.le hρ0 hρ_bound f).trans
        (bridging_hypercontractivity p u hp hp2 hu2 f)
    · -- Case 2: 1 ≤ p ≤ u ≤ 2 (low norms)
      push_neg at hu2
      rcases eq_or_lt_of_le hp with rfl | hp1
      · -- p = 1 edge case: ρ = 0 and T_0 f is constant = E[f]
        simp only [sub_self, zero_div, Real.sqrt_zero] at hρ_bound
        have hρ_zero : ρ = 0 := le_antisymm hρ_bound hρ0
        subst hρ_zero
        simp only [noiseOp_zero, expect_eq_fintypeExpect, Fintype.expect_const, div_one,
          Real.rpow_one]
        rw [one_div, Real.rpow_rpow_inv (abs_nonneg _) (ne_of_gt (zero_lt_one.trans hu1))]
        exact Finset.abs_expect_le Finset.univ f
      · exact (noise_rpow_expect_mono u hu1.le hρ0 hρ_bound f).trans
          (low_norms_hypercontractivity p u hp1 hpu hu2.le f)
  · -- Case 3: 2 ≤ p ≤ u (high norms)
    push_neg at hp2
    exact high_norms_hypercontractivity p u (le_of_lt hp2) hpu ρ hρ0 hρ1 hρ_bound f

/-! ## General Two-Function Hypercontractivity -/

/--
**General Two-Function Hypercontractivity Theorem.**
For finite `1 ≤ p ≤ u` with `u ≥ 2` and `0 ≤ ρ ≤ √((p-1)/(u-1))`:
  `⟨f, T_ρ g⟩ ≤ (𝔼[|f|^{u/(u-1)}])^{(u-1)/u} · (𝔼[|g|^p])^{1/p}`

Derived from the one-function theorem via `one_function_iff_two_function_hypercontractivity`.
This finite cube parameterization does not assert the source's infinite-exponent endpoints
or every parameter case of its abstract two-function formulation.
**Source:** [OD14, §10.1; Prop. 10.4]. -/
theorem general_two_function_hypercontractivity {n : ℕ}
    (p u : ℝ) (hp : 1 ≤ p) (hpu : p ≤ u) (hu : 2 ≤ u)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ_bound : ρ ≤ Real.sqrt ((p - 1) / (u - 1)))
    (f g : BooleanFunc n) :
    innerProduct f (noiseOp ρ g) ≤
    (expect (fun x => |f x| ^ (u / (u - 1)))) ^ ((u - 1) / u) *
    (expect (fun x => |g x| ^ p)) ^ (1 / p) := by
  have hu1 : 1 < u := by linarith
  exact ((one_function_iff_two_function_hypercontractivity p u hp hpu hu ρ hρ0 hρ1 hρ_bound).mp
    (fun f' => general_one_function_hypercontractivity p u hp hpu hu1 ρ hρ0 hρ1 hρ_bound f')) f g

end BooleanAnalysis.Hypercontractivity
