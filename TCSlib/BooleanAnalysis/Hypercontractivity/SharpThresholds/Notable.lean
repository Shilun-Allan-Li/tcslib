/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.Hypercontractivity.Products.Applications
import TCSlib.BooleanAnalysis.Hypercontractivity.Randomization.General

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Estimates for input-dependent spectral truncation

## Main definitions

The local tests and retained families are those of `Randomization.Definitions`.

## Main results

* Randomized fourth moment and coordinate bounds for the proof of Theorem 10.47.
* Truncation of the notable set and counting the resulting family.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014, May 2021 arXiv edition, §10.5, Theorem 10.47 and Lemma 10.48.
-/

open scoped Classical
namespace BooleanAnalysis.Hypercontractivity
noncomputable section
namespace Notable
open Finset RandomizationAux RandomizationProjectionAux

universe u
variable {n : ℕ} (P : FiniteProduct.{u} n) (f : P.Point → ℝ)

/-- At the special exponents the randomized noise bound holds at the level
of moments. [OD14, Thm. 10.44] -/
private lemma contraction (q : ℝ) (hq : q = 4 ∨ q = 4/3) :
    P.expect (fun x => cubeLpNorm q (fun r => randomization P (P.noise (2/5) f) r x) ^ q) ≤
      P.expect (fun x => |f x| ^ q) := by
  have h : 1 < q := by rcases hq with rfl | rfl <;> norm_num
  obtain ⟨c, _, _, hc, hc'⟩ := randomized_noise_contraction q h
  have hm := hc' n P f
  rw [hc hq, randomizationNorm_eq_rpow, P.norm_eq_rpow] at hm
  have hq' := zero_lt_one.trans h
  simp only [cubeLpNorm_rpow _ q hq']
  exact (Real.rpow_le_rpow_iff
    (P.expect_nonneg fun _ => expect_rpow_abs_nonneg _ _)
    (P.expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    (by positivity : 0 < 1/q)).mp hm

/-- Variance is bounded by total influence since every nonconstant component
has degree at least one. [OD14, §8.3] -/
theorem variance_le_influence : P.variance f ≤ P.totalInfluence f := by
  rw [variance_eq_sum_components, totalInfluence_eq_sum_card_components]
  apply sum_le_sum
  intro S _
  have h := P.expect_nonneg (fun x => sq_nonneg (P.component S f x))
  split
  · exact mul_nonneg (by positivity) h
  · rename_i hs
    exact le_mul_of_one_le_left h (by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hs))

/-- Fourth moment control of the damped nonconstant spectral mass.
[OD14, proof of Thm. 10.47]

**Proof sketch.** Center the function to remove the empty component. Parseval
and Cauchy–Schwarz bound the squared local mass by a fourth moment over signs.
Contract the randomization, then use the bound two on the centered function. -/
theorem fourth (hf : P.IsBoolean f) :
    P.expect (fun x => (∑ S : Finset (Fin n), if S = ∅ then 0 else
      ((2/5 : ℝ) ^ S.card * P.component S f x) ^ 2) ^ 2) ≤ 4 * P.totalInfluence f := by
  let g := fun x => f x - P.expect f
  have hg (S : Finset (Fin n)) (x : P.Point) :
      P.component S g x = if S = ∅ then 0 else P.component S f x := by
    change P.component S (fun y => f y - P.expect f) x = _
    rw [P.component_sub]
    have h : (fun _ => P.expect f) = P.component ∅ f := funext fun y => (P.component_empty f y).symm
    rw [h, component_component]
    split <;> simp
  have hmean : -1 ≤ P.expect f ∧ P.expect f ≤ 1 := by
    constructor
    · rw [← P.expect_const (-1)]
      exact P.expect_mono (fun x => by rcases hf x with h | h <;> norm_num [h])
    · rw [← P.expect_const 1]
      exact P.expect_mono (fun x => by rcases hf x with h | h <;> norm_num [h])
  refine le_trans ?_ ((contraction P g 4 (.inl rfl)).trans ?_)
  · apply P.expect_mono
    intro x
    let G := fun r => randomization P (P.noise (2/5) g) r x
    have he := expect_cs_sq G (fun _ => 1)
    rw [cubeLpNorm_rpow _ _ (by norm_num)]
    simp only [one_pow, mul_one, ThresholdFunctions.expect_const, G,
      randomization_pointwise_parseval, component_noise, hg] at he
    simpa only [Real.rpow_ofNat, (show Even 4 by decide).pow_abs,
      mul_ite, mul_zero, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using he
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (variance_le_influence P f) (by norm_num))
    rw [P.variance_eq_expect, ← P.expect_const_mul]
    apply P.expect_mono
    intro x
    have h : (f x - P.expect f) ^ 2 ≤ 4 := by
      rcases hf x with h | h <;> rw [h] <;> nlinarith [hmean.1, hmean.2]
    dsimp [g]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      (show Even 4 by decide).pow_abs]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (f x - P.expect f))]

/-- The randomized moment of each noisy Laplacian is bounded by its influence.
[OD14, proof of Thm. 10.47] -/
theorem moment (hf : P.IsBoolean f) (i : Fin n) :
    P.expect (fun x => cubeLpNorm (4/3)
      (fun r => randomization P (P.noise (2/5) (P.laplacian i f)) r x) ^ (4/3 : ℝ)) ≤
      P.influence i f :=
  (contraction P (P.laplacian i f) _ (.inr rfl)).trans
    (product_laplacian_abs_moment_le_influence P f hf i _ (by norm_num) (by norm_num))

private lemma recovery_cost {m : ℕ} {k : ℝ} (hm : (m : ℝ) ≤ k) :
    (75 / 4 : ℝ) ^ m ≤ Real.exp (8*k) := by
  have h := Real.add_one_le_exp 1
  calc
    _ ≤ (Real.exp 1 ^ 8) ^ m := by
      gcongr
      exact (show (75/4:ℝ) ≤ (1+1)^8 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) h _)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith [hm]

/-- The mass on a coordinate at degrees up to the cutoff is recovered from
its doubly damped second moment at exponential cost. [OD14, Lem. 10.48] -/
theorem recover (x : P.Point) (i : Fin n) (k : ℝ) :
    (∑ S : Finset (Fin n), if i ∈ S ∧ (S.card : ℝ) ≤ k then P.component S f x ^ 2 else 0) ≤
    Real.exp (8*k) * cubeLpNorm 2 (noiseOp (1/Real.sqrt 3)
      (fun r => randomization P (P.noise (2/5) (P.laplacian i f)) r x)) ^ 2 := by
  rw [← randomization_cube_noise, ← Real.rpow_two, cubeLpNorm_rpow _ _ (by norm_num)]
  simp only [Real.rpow_two, sq_abs, randomization_pointwise_parseval, component_noise,
    component_laplacian, mul_sum]
  apply sum_le_sum
  intro S _
  split
  · rename_i hs
    rw [if_pos hs.1]
    have he := recovery_cost hs.2
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he (by positivity))
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm S.card, pow_mul,
      show (1/Real.sqrt 3)^2 = 1/3 by rw [div_pow, Real.sq_sqrt (by norm_num), one_pow], ← pow_mul (2/5 : ℝ), mul_comm S.card,
      pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
    norm_num
  · exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- Nonconstant mass through degree `k`. [OD14, proof of Thm. 10.47] -/
def low (k : ℝ) (x : P.Point) : ℝ :=
  ∑ S : Finset (Fin n), if S ≠ ∅ ∧ (S.card : ℝ) ≤ k then P.component S f x ^ 2 else 0

/-- The low mass sums squares over nonempty sets through the cutoff. -/
lemma low_eq (k : ℝ) (x : P.Point) : low P f k x =
    ∑ S : Finset (Fin n), if S ≠ ∅ ∧ (S.card : ℝ) ≤ k then P.component S f x ^ 2 else 0 := rfl

/-- The second moment of low mass costs at most an exponential in the cutoff
times total influence. [OD14, proof of Thm. 10.47]

**Proof sketch.** Undo the damping on each retained component before applying
the randomized fourth moment estimate. -/
theorem low_sq (hf : P.IsBoolean f) (k : ℝ) :
    P.expect (fun x => low P f k x ^ 2) ≤ Real.exp (8*k) ^ 2 * (4 * P.totalInfluence f) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fourth P f hf) (sq_nonneg _))
  rw [← P.expect_const_mul]
  apply P.expect_mono
  intro x
  rw [← mul_pow, low_eq, mul_sum]
  apply pow_le_pow_left₀ (sum_nonneg fun S _ => by split <;> positivity)
  apply sum_le_sum
  intro S _
  split
  · rename_i hs
    rw [if_neg hs.1, mul_pow]
    have he : (25/4 : ℝ) ^ S.card ≤ Real.exp (8*k) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (25/4:ℝ) ≤ 75/4) _).trans
        (recovery_cost hs.2)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he (by positivity))
    rw [← pow_mul, mul_comm S.card, pow_mul, ← mul_assoc, ← mul_pow]
    norm_num
  · split <;> positivity

/-- The expected number of notable coordinates times the threshold is
bounded by total influence. [OD14, proof of Thm. 10.47] -/
theorem count (τ : ℝ) :
    τ * P.expect (fun x => ((notableCoordinates P f τ x).card : ℝ)) ≤ P.totalInfluence f := by
  rw [← P.expect_const_mul, P.totalInfluence_eq_sum]
  refine le_trans (b := P.expect fun x => ∑ i : Fin n, ∑ S : Finset (Fin n),
    if i ∈ S then P.component S f x ^ 2 else 0) ?_ ?_
  · apply P.expect_mono
    intro x
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum fun i hi => (mem_notableCoordinates_iff P f τ x i).mp hi) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      sum_nonneg fun _ _ => by split <;> positivity
  · rw [P.expect_sum univ (fun i x => ∑ S : Finset (Fin n),
      if i ∈ S then P.component S f x ^ 2 else 0)]
    apply sum_le_sum
    intro i _
    rw [influence_eq_sum_components, P.expect_sum univ (fun S x =>
      if i ∈ S then P.component S f x ^ 2 else 0)]
    apply sum_le_sum
    intro S _
    by_cases hi : i ∈ S <;> simp [hi, P.expect_const]

/-- The contribution of sets missing a proposed coordinate cover is bounded by
the sum of the omitted coordinate masses. [OD14, proof of Thm. 10.47] -/
private lemma uncovered (x : P.Point) (k : ℝ) (J : Finset (Fin n)) :
    (∑ S : Finset (Fin n), if (¬ S ⊆ J) ∧ (S.card : ℝ) ≤ k then P.component S f x ^ 2 else 0) ≤
    ∑ i ∈ univ \ J, ∑ S : Finset (Fin n),
      if i ∈ S ∧ (S.card : ℝ) ≤ k then P.component S f x ^ 2 else 0 := by
  rw [sum_comm (s := univ \ J)]
  apply sum_le_sum
  intro S _
  have h (i : Fin n) : 0 ≤
      if i ∈ S ∧ (S.card : ℝ) ≤ k then P.component S f x ^ 2 else 0 := by split <;> positivity
  split
  · rename_i hs
    obtain ⟨i, hi, hj⟩ := not_subset.mp hs.1
    simpa only [if_pos (And.intro hi hs.2)] using
      single_le_sum (fun i _ => h i) (mem_sdiff.mpr ⟨mem_univ i, hj⟩)
  · exact sum_nonneg fun i _ => h i

/-- Truncation of a large cover costs at most a scaled fourth moment plus
a scaled count of the original coordinates. [OD14, proof of Thm. 10.47]

**Proof sketch.** When the cover is small, charge each omitted component to a
missing coordinate. Otherwise discard all nonempty components and apply the
arithmetic-geometric mean inequality with the lower bound on the count. -/
private lemma truncate (x : P.Point) (k c : ℝ) (hc : 0 < c)
    (J : Finset (Fin n)) (m : Fin n → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hmiss : ∀ i ∉ J, (∑ S : Finset (Fin n),
      if i ∈ S ∧ (S.card : ℝ) ≤ k then P.component S f x ^ 2 else 0) ≤ m i / c) :
    (∑ S : Finset (Fin n), if (¬ S ⊆ (if (J.card : ℝ) ≤ c^10 then J else ∅)) ∧
        (S.card : ℝ) ≤ k then P.component S f x ^ 2 else 0) ≤
      (∑ i, m i) / c + (low P f k x ^ 2 / c^3 + (J.card : ℝ) / c^7) := by
  split
  · refine le_trans (uncovered P f x k J) (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [sum_div]
    exact (sum_le_sum fun i hi => hmiss i (mem_sdiff.mp hi).2).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => div_nonneg (hm i) hc.le)
  · rename_i h
    simp only [subset_empty]
    rw [← low_eq]
    refine le_add_of_nonneg_of_le (div_nonneg (sum_nonneg fun i _ => hm i) hc.le) ?_
    have hJ : c^3 ≤ (J.card : ℝ) / c^7 := by
      rw [le_div_iff₀ (by positivity), ← pow_add]
      exact (not_le.mp h).le
    refine le_trans ?_ (add_le_add_left hJ _)
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (low P f k x - c^3), sq_nonneg (low P f k x)]

/-- The expected discarded mass through degree `k` is at most six times
the influence divided by the recovery factor. [OD14, Thm. 10.47]

**Proof sketch.** Apply the pointwise truncation estimate with the randomized
moments as charges. Their sum costs one influence, the fourth moment costs
four and the coordinate count costs one more. -/
theorem truncation_with_count (hf : P.IsBoolean f) (k : ℝ)
    (m : Fin n → P.Point → ℝ) (hm : ∀ i x, 0 ≤ m i x)
    (hm' : ∀ i, P.expect (m i) ≤ P.influence i f)
    (hmiss : ∀ x i, i ∉ notableCoordinates P f (1 / Real.exp (8*k)^6) x →
      (∑ S : Finset (Fin n), if i ∈ S ∧ (S.card : ℝ) ≤ k then P.component S f x ^ 2 else 0)
        ≤ m i x / Real.exp (8*k)) :
    ∃ J : P.Point → Finset (Fin n),
      P.expect (fun x => ((J x).card : ℝ)) ≤ Real.exp (48*k) * P.totalInfluence f ∧
      (∀ x, ((J x).card : ℝ) ≤ Real.exp (80*k)) ∧
      P.expect (fun x => ∑ S : Finset (Fin n),
        if (¬ S ⊆ J x) ∧ (S.card : ℝ) ≤ k then P.component S f x ^ 2 else 0) ≤
      6 * P.totalInfluence f / Real.exp (8*k) := by
  let c := Real.exp (8*k)
  have hc : 0 < c := Real.exp_pos _
  let A := notableCoordinates P f (1 / c^6)
  refine ⟨fun x => if ((A x).card : ℝ) ≤ c^10 then A x else ∅, ?_, ?_, ?_⟩
  · have h := count P f (1/c^6)
    rw [one_div, inv_mul_le_iff₀ (by positivity)] at h
    rw [show (48:ℝ)*k = (6:ℕ)*(8*k) by push_cast; ring, Real.exp_nat_mul]
    refine le_trans ?_ h
    apply P.expect_mono
    intro x
    dsimp only [A, one_div]
    split <;> simp
  · intro x
    rw [show (80:ℝ)*k = (10:ℕ)*(8*k) by push_cast; ring, Real.exp_nat_mul]
    dsimp only
    split
    · assumption
    · simp; positivity
  refine le_trans (P.expect_mono fun x => truncate P f x k c hc (A x)
    (fun i => m i x) (fun i => hm i x) (hmiss x)) ?_
  have divE (g : P.Point → ℝ) (d : ℝ) :
      P.expect (fun x => g x / d) = P.expect g / d := by
    simp only [div_eq_inv_mul, P.expect_const_mul]
  rw [P.expect_add, P.expect_add, divE, divE, divE, P.expect_sum univ m]
  have hsum : ∑ i, P.expect (m i) ≤ P.totalInfluence f := by
    rw [P.totalInfluence_eq_sum]
    exact sum_le_sum fun i _ => hm' i
  have hA : P.expect (fun x => ((A x).card : ℝ)) / c^7 ≤ P.totalInfluence f / c := by
    have h := count P f (1/c^6)
    rw [show 1/c^6 = (c^6)⁻¹ by rw [one_div], inv_mul_le_iff₀ (by positivity)] at h
    rw [div_le_div_iff₀ (by positivity) hc]
    rw [show P.totalInfluence f * c^7 = c^6 * P.totalInfluence f * c by ring]
    apply mul_le_mul_of_nonneg_right _ hc.le
    simpa only [A, one_div] using h
  refine le_trans (add_le_add (div_le_div_of_nonneg_right hsum hc.le)
    (add_le_add (div_le_div_of_nonneg_right (low_sq P f hf k) (by positivity)) hA)) ?_
  change _ + (c^2 * _ / c^3 + _) ≤ _ / c
  field_simp
  linarith

/-- A cover of size at most `exp(80 k)` retains at most `exp(81 k²)` sets.
[OD14, Thm. 10.47]

**Proof sketch.** Encode each subset by at most the floor of the cutoff many
entries, with an extra padding symbol. Below degree one only the empty set remains. -/
theorem family_card (J : Finset (Fin n)) (k : ℝ) (hJ : (J.card : ℝ) ≤ Real.exp (80*k)) :
    ((notableFamily J k).card : ℝ) ≤ Real.exp (81*k^2) := by
  rw [notableFamily_eq]
  refine le_trans (Nat.cast_le.mpr (le_trans (card_le_card ?_)
    (KKL.card_bounded_subsets_le J ⌊k⌋₊))) ?_
  · intro S h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1, Nat.le_floor (mem_filter.mp h).2⟩
  push_cast
  by_cases hk : 1 ≤ k
  · calc
      _ ≤ Real.exp (81*k) ^ ⌊k⌋₊ := by
        apply pow_le_pow_left₀ (by positivity)
        rw [show 81*k = 80*k + k by ring, Real.exp_add]
        nlinarith [Real.add_one_le_exp k, Real.add_one_le_exp (80*k)]
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith : 0 ≤ k))
          (by linarith : 0 ≤ k)]
  · rw [Nat.floor_eq_zero.mpr (not_le.mp hk), pow_zero]
    exact Real.one_le_exp (by positivity)

/-- Real cutoffs at influence divided by error discard at most the error
above the cutoff. [OD14, Thm. 10.47] -/
private lemma tail (ε : ℝ) (hε : 0 < ε) (k : ℝ) (hk : P.totalInfluence f ≤ k * ε) :
    P.expect (fun x => ∑ S : Finset (Fin n),
      if k < (S.card : ℝ) then P.component S f x ^ 2 else 0) ≤ ε := by
  let d := ⌊k⌋₊
  have hi : 0 ≤ P.totalInfluence f := by
    rw [P.totalInfluence_eq_sum]; exact sum_nonneg fun i _ => P.influence_nonneg i f
  have hk' : 0 ≤ k := nonneg_of_mul_nonneg_left (hi.trans hk) hε
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (d : ℝ) + 1)
  rw [P.expect_sum univ (fun S x => if k < (S.card : ℝ) then P.component S f x ^ 2 else 0)]
  refine le_trans ?_ ((component_tail_le_totalInfluence P f d).trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro S _
    simp only [← Nat.floor_lt hk']
    by_cases hs : ⌊k⌋₊ < S.card
    · simp only [d, if_pos hs, le_refl]
    · simp only [d, if_neg hs, P.expect_const, le_refl]
  · exact hk.trans (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one k).le hε.le)

/-- Combining the two discarded parts gives the desired error. [OD14, Thm. 10.47]

**Proof sketch.** Split the loss into the degree tail and the missing low-degree
sets. The exponential recovery factor dominates six times the cutoff. -/
theorem combine_le (ε : ℝ) (hε : 0 < ε) (k : ℝ) (hk : P.totalInfluence f ≤ k * ε)
    (J : P.Point → Finset (Fin n))
    (hJ : P.expect (fun x => ∑ S : Finset (Fin n),
        if (¬ S ⊆ J x) ∧ (S.card : ℝ) ≤ k then P.component S f x ^ 2 else 0) ≤
      6 * P.totalInfluence f / Real.exp (8*k)) :
    P.expect (fun x => ∑ S : Finset (Fin n),
      if S ∈ notableFamily (J x) k then 0 else P.component S f x ^ 2) ≤ 2 * ε := by
  refine le_trans ?_ ((add_le_add (tail P f ε hε k hk) hJ).trans ?_)
  · rw [← P.expect_add]
    apply P.expect_mono
    intro x
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro S _
    by_cases h : S ⊆ J x <;> by_cases hd : (S.card : ℝ) ≤ k <;>
      simp [notableFamily_eq, h, hd, show k < (S.card : ℝ) ↔ ¬ (S.card : ℝ) ≤ k from not_le.symm]
  · have he : 6*k ≤ Real.exp (8*k) := by
      rcases le_total k 0 with h | h
      · linarith [Real.exp_pos (8*k)]
      · linarith [Real.add_one_le_exp (8*k)]
    rw [two_mul]
    apply add_le_add_left
    rw [div_le_iff₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right he hε.le]

end Notable
end
end BooleanAnalysis.Hypercontractivity
