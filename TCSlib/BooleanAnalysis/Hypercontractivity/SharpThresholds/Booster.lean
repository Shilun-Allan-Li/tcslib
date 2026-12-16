/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Notable
import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Definitions

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Extracting a signed booster

## Main definitions

A booster changes the conditional mean in a specified direction.

## Main results

* A small family retaining most of the spectrum gives a frequently occurring booster.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014, May 2021 arXiv edition, §10.5, Bourgain's Sharp Threshold Theorem.
-/

open scoped Classical
namespace BooleanAnalysis.Hypercontractivity
noncomputable section
namespace Booster
open Finset RandomizationAux

universe u
variable {n : ℕ} (P : FiniteProduct.{u} n) (f : P.Point → ℝ)

private lemma bounded (hf : P.IsBoolean f) (T : Finset (Fin n)) (x : P.Point) :
    |P.condExp T f x| ≤ 1 := by
  rw [P.condExp_apply, abs_le]
  constructor
  · rw [← P.expect_const (-1)]
    apply P.expect_mono
    intro y
    rcases hf (fun i => if i ∈ T then x i else y i) with h | h <;> linarith
  · rw [← P.expect_const 1]
    apply P.expect_mono
    intro y
    rcases hf (fun i => if i ∈ T then x i else y i) with h | h <;> linarith

/-- If all restrictions within a nonempty set shift the mean by at most
`δ`, inclusion-exclusion bounds its component by `2^|S| δ`. [OD14, Def. 10.46] -/
private lemma component_bound (S : Finset (Fin n)) (hS : S ≠ ∅) (x : P.Point)
    (δ : ℝ) (hδ : ∀ T ⊆ S, |P.condExp T f x - P.expect f| ≤ δ) :
    |P.component S f x| ≤ 2 ^ S.card * δ := by
  have hzero : P.component S (P.component ∅ f) x = 0 := by
    rw [component_component, if_neg hS]
  rw [← sub_zero (P.component S f x), ← hzero, P.component_eq_sum, P.component_eq_sum,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← show (S.powerset.card : ℝ) = 2 ^ S.card by simp, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro T hT
  rw [condExp_component, if_pos (empty_subset T), P.component_empty, ← mul_sub,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hδ T (mem_powerset.mp hT)

private def event (k t : ℝ) (x : P.Point) : Prop :=
  ∃ T : Finset (Fin n), (T.card : ℝ) ≤ k ∧ IsBooster P f T x t

private def flag (k t : ℝ) (x : P.Point) : ℝ := if event P f k t x then 1 else 0

private lemma flag_nonneg (k t : ℝ) (x : P.Point) : 0 ≤ flag P f k t x := by
  simp only [flag]; split <;> norm_num

private lemma shift (hf : P.IsBoolean f) (T : Finset (Fin n)) (x : P.Point) :
    |P.condExp T f x - P.expect f| ≤ 2 := by
  have h := bounded P f hf ∅ x
  rw [P.condExp_empty] at h
  exact (abs_sub _ _).trans (by linarith [bounded P f hf T x])

/-- A conditional shift larger than the chosen tolerance forces one of
the signed booster events. [OD14, Def. 10.46] -/
private lemma shift_le_flags (hf : P.IsBoolean f) {k t : ℝ} (ht : 0 < t)
    (x : P.Point) (T : Finset (Fin n)) (hT : (T.card : ℝ) ≤ k) :
    |P.condExp T f x - P.expect f| ≤ t + 2 * flag P f k t x + 2 * flag P f k (-t) x := by
  have h := shift P f hf T x
  by_cases hp : event P f k t x
  · have he : flag P f k t x = 1 := if_pos hp
    linarith [flag_nonneg P f k (-t) x]
  by_cases hm : event P f k (-t) x
  · have he : flag P f k (-t) x = 1 := if_pos hm
    linarith [flag_nonneg P f k t x]
  simp only [flag, if_neg hp, if_neg hm, mul_zero, add_zero, abs_le]
  constructor
  · by_contra! hlt
    exact hm ⟨T, hT, (isBooster_iff ..).mpr (.inr ⟨by linarith, by linarith⟩)⟩
  · by_contra! hlt
    exact hp ⟨T, hT, (isBooster_iff ..).mpr (.inl ⟨ht, by linarith⟩)⟩

/-- Each retained square is bounded by a constant times the tolerance and
the two event indicators. [OD14, §10.5, Bourgain's Sharp Threshold Theorem]

**Proof sketch.** Bound one factor using the trivial conditional shift bound
two and the other using the booster events. Each inclusion-exclusion costs
at most the exponential of the degree cutoff. -/
private lemma retained_sq (hf : P.IsBoolean f) {k t : ℝ} (ht : 0 < t)
    (x : P.Point) (S : Finset (Fin n)) (hs : S ≠ ∅) (hd : (S.card : ℝ) ≤ k) :
    P.component S f x ^ 2 ≤ Real.exp (2*k) * 2 *
      (t + 2 * flag P f k t x + 2 * flag P f k (-t) x) := by
  have he : (2 : ℝ) ^ S.card ≤ Real.exp k := by
    calc
      _ ≤ Real.exp 1 ^ S.card :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
      _ ≤ _ := by rw [← Real.exp_nat_mul, mul_one]; exact Real.exp_le_exp.mpr hd
  have h₁ := component_bound P f S hs x 2 (fun T _ => shift P f hf T x)
  have h₂ := component_bound P f S hs x _
    (fun T hT => shift_le_flags P f hf ht x T ((Nat.cast_le.mpr (card_le_card hT)).trans hd))
  have h₃ := flag_nonneg P f k t x
  have h₄ := flag_nonneg P f k (-t) x
  rw [← sq_abs, pow_two, two_mul, Real.exp_add]
  refine (mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_right he (by norm_num)))
    (h₂.trans (mul_le_mul_of_nonneg_right he (by positivity))) (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- Average the retained bound and charge all other squares to the specified
error. [OD14, §10.5, Bourgain's Sharp Threshold Theorem]

**Proof sketch.** The variance is the sum of the nonconstant squared components.
At each input charge the retained ones to the two booster indicators with a
uniform multiplicity bound. Linearity of expectation turns these into probabilities. -/
private lemma variance_bound (hf : P.IsBoolean f) {k t M : ℝ} (ht : 0 < t)
    (J : P.Point → Finset (Fin n))
    (hJ : ∀ x, ((notableFamily (J x) k).card : ℝ) ≤ M) :
    P.variance f ≤ P.expect (fun x => ∑ S : Finset (Fin n),
        if S ∈ notableFamily (J x) k then 0 else P.component S f x ^ 2) +
      M * (Real.exp (2*k) * 2 * (t + 2 * P.prob (event P f k t) +
        2 * P.prob (event P f k (-t)))) := by
  let a := fun (S : Finset (Fin n)) x => if S = ∅ then 0 else P.component S f x ^ 2
  have hv : P.variance f = P.expect (fun x => ∑ S, a S x) := by
    rw [variance_eq_sum_components, P.expect_sum univ a]
    apply sum_congr rfl
    intro S _
    by_cases h : S = ∅ <;> simp [a, h, P.expect_const]
  have prob (s : ℝ) : P.prob (event P f k s) = P.expect (flag P f k s) :=
    P.prob_eq_expect _
  have hc : (t + 2 * P.prob (event P f k t) + 2 * P.prob (event P f k (-t))) =
      P.expect (fun x => t + 2 * flag P f k t x + 2 * flag P f k (-t) x) := by
    rw [P.expect_add, P.expect_add, P.expect_const, P.expect_const_mul, P.expect_const_mul,
      prob, prob]
  rw [hv, hc, ← P.expect_const_mul, ← P.expect_const_mul, ← P.expect_add]
  apply P.expect_mono
  intro x
  let F := notableFamily (J x) k
  let B := Real.exp (2*k) * 2 * (t + 2 * flag P f k t x + 2 * flag P f k (-t) x)
  have hB : 0 ≤ B := by
    have hp := flag_nonneg P f k t x
    have hm := flag_nonneg P f k (-t) x
    dsimp [B]; positivity
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right (hJ x) hB) _)
  have he : (F.card : ℝ) * B = ∑ S : Finset (Fin n), if S ∈ F then B else 0 := by simp
  rw [he, ← sum_add_distrib]
  apply sum_le_sum
  intro S _
  by_cases h : S ∈ notableFamily (J x) k
  · have hd := h
    rw [notableFamily_eq] at hd
    rw [if_pos h, if_pos (show S ∈ F from h), zero_add]
    by_cases hs : S = ∅
    · simpa [a, hs] using hB
    · simpa [a, hs] using retained_sq P f hf ht x S hs (mem_filter.mp hd).2
  · rw [if_neg h, if_neg (show S ∉ F from h), add_zero]
    simp only [a]
    split
    · exact sq_nonneg _
    · exact le_rfl

/-- With the chosen tolerance, even the full multiplicity of the family
cannot offset the exponential decay. [OD14, §10.5] -/
private lemma small {k : ℝ} (hk : 4 ≤ k) (D : ℝ) :
    Real.exp (D*k^2) * (Real.exp (2*k) * 2 *
      (5 * Real.exp (-(D+10)*k^2))) < 1/200 := by
  have he : (2000 : ℝ) < Real.exp (10*k^2 - 2*k) := by
    calc
      _ < (1+1:ℝ)^12 := by norm_num
      _ ≤ Real.exp 1 ^ 12 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith
  calc
    _ = 10 * Real.exp (-(10*k^2 - 2*k)) := by
      rw [show -(10*k^2 - 2*k) = D*k^2 + 2*k + -(D+10)*k^2 by ring,
        Real.exp_add, Real.exp_add]
      ring
    _ < _ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
      linarith

/-- A notable family with error at most one half of the required variance
forces a booster in a fixed direction. [OD14, §10.5, Bourgain's Sharp Threshold Theorem]

**Proof sketch.** Otherwise both event probabilities are below the tolerance.
The variance estimate would then bound the retained contribution by five
times the tolerance times the component and family bounds, too small. -/
theorem extract (hf : P.IsBoolean f) (hv : 1/100 ≤ P.variance f)
    {k D : ℝ} (hk : 4 ≤ k) (J : P.Point → Finset (Fin n))
    (hJ : ∀ x, ((notableFamily (J x) k).card : ℝ) ≤ Real.exp (D*k^2))
    (herr : P.expect (fun x => ∑ S : Finset (Fin n),
      if S ∈ notableFamily (J x) k then 0 else P.component S f x ^ 2) ≤ 1/200) :
    ∃ τ : ℝ, Real.exp (-(D+10)*k^2) = |τ| ∧
      |τ| ≤ P.prob (fun x => ∃ T : Finset (Fin n),
        (T.card : ℝ) ≤ k ∧ IsBooster P f T x τ) := by
  let t := Real.exp (-(D+10)*k^2)
  have ht : 0 < t := Real.exp_pos _
  by_cases hp : t ≤ P.prob (event P f k t)
  · exact ⟨t, (abs_of_pos ht).symm, by rw [abs_of_pos ht]; exact hp⟩
  refine ⟨-t, by rw [abs_neg, abs_of_pos ht], ?_⟩
  rw [abs_neg, abs_of_pos ht]
  change t ≤ P.prob (event P f k (-t))
  by_contra hm
  have hs : t + 2 * P.prob (event P f k t) + 2 * P.prob (event P f k (-t)) ≤ 5*t := by
    linarith
  have h := (variance_bound P f hf ht J hJ).trans
    (add_le_add herr (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)))
  linarith [show Real.exp (D*k^2) * (Real.exp (2*k) * 2 * (5*t)) < 1/200 from small hk D]

end Booster
end
end BooleanAnalysis.Hypercontractivity
