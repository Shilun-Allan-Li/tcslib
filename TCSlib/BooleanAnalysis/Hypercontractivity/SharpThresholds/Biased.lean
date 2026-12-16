/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Definitions
import TCSlib.BooleanAnalysis.Hypercontractivity.Products.Applications
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# The derivative of a symmetric threshold curve

## Main definitions

We use the biased cube law and threshold curve from `SharpThresholds.Definitions`.

## Main results

* The Margulis–Russo identity and the differential inequality from product KKL.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014, May 2021 arXiv edition, §8.4 and Theorem 10.29.
-/

open scoped Classical
namespace BooleanAnalysis.Hypercontractivity

variable {n : ℕ}
open Function Finset

noncomputable section

private def bitWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- The finite Bernoulli product with true probability `p`. [OD14, §8.4] -/
def biasedLaw (n : ℕ) (p : ℝ) (hp : 0 < p) (hp' : p < 1) : FiniteProduct n where
  Ω _ := Bool
  fintypeΩ _ := inferInstance
  weight _ := bitWeight p
  weight_pos _ b := by cases b <;> simp [bitWeight, hp, hp']
  weight_sum _ := by simp [bitWeight]

/-- Each coordinate of the biased law has Bernoulli weights. [OD14, §8.4] -/
theorem biasedLaw_weight (p : ℝ) (hp : 0 < p) (hp' : p < 1) (i : Fin n) (b : Bool) :
    (biasedLaw n p hp hp').weight i b = if b then p else 1-p := rfl

private def mean (p : ℝ) (g : BoolCube n → ℝ) : ℝ :=
  ∑ x, (∏ i, bitWeight p (x i)) * g x

private def pivot (f : BoolCube n → Bool) (i : Fin n) (x : BoolCube n) : ℝ :=
  if f (update x i false) = f (update x i true) then 0 else 1

private def signOutput (f : BoolCube n → Bool) (x : BoolCube n) : ℝ :=
  if f x then 1 else -1

/-- Pairing inputs differing at one bit suffices to compare sums on the cube. -/
private lemma sum_pair (i : Fin n) (g h : BoolCube n → ℝ)
    (he : ∀ x, g (update x i false) + g (update x i true) =
      h (update x i false) + h (update x i true)) : ∑ x, g x = ∑ x, h x := by
  let e : Equiv.Perm (BoolCube n) :=
    Involutive.toPerm (fun x => flipBit x i) (fun x => flipBit_flipBit x i)
  have pair (x : BoolCube n) : g x + g (e x) = h x + h (e x) := by
    change g x + g (update x i (!(x i))) = h x + h (update x i (!(x i)))
    have hx : update x i (x i) = x := update_eq_self i x
    cases hi : x i <;> rw [hi] at hx
    · simpa [hx] using he x
    · simpa [hx, add_comm] using he x
  have H := Finset.sum_congr (s₁ := univ) rfl (fun x _ => pair x)
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp e g, Equiv.sum_comp e h] at H
  linarith

private lemma erase_update (i : Fin n) (p : ℝ) (x : BoolCube n) (b : Bool) :
    (∏ j ∈ univ.erase i, bitWeight p (update x i b j)) =
      ∏ j ∈ univ.erase i, bitWeight p (x j) := by
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

private lemma weight_update (i : Fin n) (p : ℝ) (x : BoolCube n) (b : Bool) :
    (∏ j, bitWeight p (update x i b j)) =
      bitWeight p b * ∏ j ∈ univ.erase i, bitWeight p (x j) := by
  rw [← mul_prod_erase _ _ (mem_univ i), update_self, erase_update]

/-- Differentiating the product law counts pivotal bits. [OD14, §8.4]

**Proof sketch.** Differentiate each factor separately. Pair the two inputs
above every assignment off the selected bit. The difference of their outputs
equals the pivotal indicator by monotonicity. -/
private lemma russo (f : BoolCube n → Bool) (hf : IsIncreasing f) (p : ℝ) :
    HasDerivAt (thresholdCurve f) (∑ i, mean p (pivot f i)) p := by
  let a := fun x : BoolCube n => if f x then (1 : ℝ) else 0
  let d := fun (i : Fin n) (x : BoolCube n) =>
    (∏ j ∈ univ.erase i, bitWeight p (x j)) * (if x i then 1 else -1) * a x
  have hd (i : Fin n) : ∑ x, d i x = mean p (pivot f i) := by
    apply sum_pair i
    intro x
    have h := hf (show update x i false ≤ update x i true from
      update_le_update_iff'.mpr (by decide))
    simp only [d, pivot, a, weight_update, erase_update, update_self, update_idem]
    cases h₀ : f (update x i false) <;> cases h₁ : f (update x i true) <;>
      simp [h₀, h₁, bitWeight] at h ⊢ <;> first | exact False.elim ((by decide : ¬true ≤ false) h) | ring
  rw [← funext hd, Finset.sum_comm]
  have hcurve : thresholdCurve f = fun q =>
      ∑ x : BoolCube n, (∏ i, bitWeight q (x i)) * a x :=
    funext (thresholdCurve_eq_sum f)
  rw [hcurve]
  apply HasDerivAt.fun_sum
  intro x _
  have hb (i : Fin n) (_ : i ∈ univ) :
      HasDerivAt (fun q => bitWeight q (x i)) (if x i then 1 else -1) p := by
    cases hi : x i
    · simpa [bitWeight] using (hasDerivAt_id' p).const_sub 1
    · exact hasDerivAt_id' p
  simpa only [d, smul_eq_mul, sum_mul] using
    (HasDerivAt.fun_finset_prod hb).mul_const (a x)

variable {p : ℝ} (hp : 0 < p) (hp' : p < 1)

include hp hp' in
private lemma mean_const (c : ℝ) : mean (n := n) p (fun _ => c) = c :=
  (biasedLaw n p hp hp').expect_const c

include hp hp' in
private lemma mean_bit (i : Fin n) (g : Bool → ℝ) :
    mean p (fun x => g (x i)) = (1 - p) * g false + p * g true := by
  rw [← mean_const (n := n) hp hp' ((1 - p) * g false + p * g true)]
  apply sum_pair i
  intro x
  simp only [weight_update, update_self]
  norm_num [bitWeight]
  ring

private lemma resample_bit (i : Fin n) (x y : BoolCube n) :
    (fun j => if j ∈ univ.erase i then x j else y j) = update x i (y i) := by
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp [hj]

/-- For signs the resampling pairing gives four times the Bernoulli variance
on each pivotal fibre, and vanishes otherwise. [OD14, §8.4] -/
private lemma influence_pivot (f : BoolCube n → Bool) (i : Fin n) :
    (biasedLaw n p hp hp').influence i (signOutput f) = 4 * p * (1 - p) * mean p (pivot f i) := by
  rw [FiniteProduct.influence_eq_resampling]
  let g (x : BoolCube n) (b : Bool) :=
    signOutput f x * (signOutput f x - signOutput f (update x i b))
  have hinner (x : BoolCube n) :
      (biasedLaw n p hp hp').expect (fun y => signOutput f x * (signOutput f x -
        signOutput f (fun j => if j ∈ univ.erase i then x j else y j))) =
        (1 - p) * g x false + p * g x true := by
    simp only [resample_bit]
    exact mean_bit hp hp' i (g x)
  simp only [hinner, FiniteProduct.expect_eq_sum, mean, Finset.mul_sum]
  change (∑ x : BoolCube n, (∏ j, bitWeight p (x j)) *
    ((1 - p) * g x false + p * g x true)) = _
  apply sum_pair i
  intro x
  simp only [weight_update, g, signOutput, pivot, update_idem]
  cases f (update x i false) <;> cases f (update x i true) <;> norm_num [bitWeight] <;> ring

private lemma variance_sign (f : BoolCube n → Bool) :
    (biasedLaw n p hp hp').variance (signOutput f) =
      4 * thresholdCurve f p * (1 - thresholdCurve f p) := by
  let P := biasedLaw n p hp hp'
  let a := fun x : BoolCube n => if f x then (1 : ℝ) else 0
  have ha : P.expect a = thresholdCurve f p := (thresholdCurve_eq_sum f p).symm
  have hs : P.expect (signOutput f) = 2 * thresholdCurve f p + (-1) := by
    rw [← ha, ← P.expect_const_mul, ← P.expect_const (-1), ← P.expect_add]
    congr 1
    funext x
    cases h : f x <;> norm_num [a, signOutput, h]
  rw [FiniteProduct.variance_eq_expect, hs]
  let t := thresholdCurve f p
  calc
    _ = P.expect (fun x => 4 * (1 - 2*t) * a x + 4 * t ^ 2) := by
      congr 1
      funext x
      cases h : f x <;> simp [a, signOutput, h, t] <;> ring
    _ = _ := by rw [P.expect_add, P.expect_const_mul, P.expect_const, ha]; dsimp [t]; ring

private lemma mean_pivot_eq (f : BoolCube n → Bool) (hs : IsTransitiveSymmetric f)
    (i j : Fin n) : mean p (pivot f i) = mean p (pivot f j) := by
  obtain ⟨σ, rfl, hσ⟩ := (isTransitiveSymmetric_iff f).mp hs i j
  let e : Equiv.Perm (BoolCube n) :=
    ⟨fun x k => x (σ k), fun x k => x (σ.symm k),
      fun x => by funext k; simp, fun x => by funext k; simp⟩
  symm
  apply Fintype.sum_equiv e
  intro x
  have he (b : Bool) : f (update (e x) i b) = f (update x (σ i) b) := by
    rw [← hσ (update x (σ i) b)]
    congr 1
    funext k
    by_cases hk : k = i
    · subst k; simp
    · rw [update_of_ne hk, update_of_ne (σ.injective.ne hk)]
      rfl
  have hw : (∏ k, bitWeight p (e x k)) = ∏ k, bitWeight p (x k) :=
    Equiv.prod_comp σ (fun k => bitWeight p (x k))
  simp only [pivot, he, hw]

/-- KKL on the biased cube, expressed as a differential inequality for the
threshold curve. [OD14, Thm. 10.29]

**Proof sketch.** Product KKL finds an influential bit. Symmetry gives all bits
that influence, so Margulis–Russo converts the sum to the derivative. -/
theorem thresholdCurve_kkl : ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (f : BoolCube n → Bool), 2 ≤ n → IsIncreasing f →
    IsTransitiveSymmetric f → ∀ p l : ℝ, 0 < l → l ≤ p → l ≤ 1 - p →
      c * Real.log n * thresholdCurve f p * (1 - thresholdCurve f p) ≤
      Real.log (1 / l) * p * (1 - p) * deriv (thresholdCurve f) p := by
  obtain ⟨c, hc, hk⟩ := product_kkl
  refine ⟨c, hc, ?_⟩
  intro n f hn hf hs p l hl hlp hlp'
  have hp := hl.trans_le hlp
  have hp' : p < 1 := by linarith
  have hhalf : l ≤ 1 / 2 := by linarith
  have hL : 0 < Real.log (1 / l) :=
    Real.log_pos ((one_lt_div hl).mpr (by linarith))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨i, hi⟩ := hk n (biasedLaw n p hp hp') l hn hl hhalf
    (by intro i b; change l ≤ bitWeight p b; cases b <;> assumption)
    (signOutput f) (by intro x; cases h : f x <;> simp [signOutput, h])
  rw [variance_sign, influence_pivot] at hi
  rw [(russo f hf p).deriv, sum_congr rfl
    (fun j (_ : j ∈ univ) => mean_pivot_eq (p := p) f hs j i), sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp at hi
  linarith only [hi]

/-- Increasing events have nondecreasing biased probability on the unit interval.
[OD14, §8.4] -/
theorem thresholdCurve_monotoneOn (f : BoolCube n → Bool) (hf : IsIncreasing f) :
    MonotoneOn (thresholdCurve f) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun p _ => (russo f hf p).continuousAt.continuousWithinAt)
    (fun p _ => (russo f hf p).differentiableAt.differentiableWithinAt) ?_
  intro p hp
  rw [interior_Icc] at hp
  rw [(russo f hf p).deriv]
  exact sum_nonneg fun i _ =>
    (biasedLaw n p hp.1 hp.2).expect_nonneg (f := pivot f i) fun x => by
      simp only [pivot]; split <;> norm_num

/-- Threshold curves of increasing events are differentiable as functions of bias.
[OD14, §8.4] -/
theorem thresholdCurve_differentiable (f : BoolCube n → Bool) (hf : IsIncreasing f) :
    Differentiable ℝ (thresholdCurve f) := fun p => (russo f hf p).differentiableAt

/-- Multiplying by an exponential integrates a one-sided linear differential
inequality. [OD14, proof of Thm. 10.29] -/
private lemma growth {F : ℝ → ℝ} (hF : Differentiable ℝ F) {a b r : ℝ}
    (hab : a ≤ b) (hd : ∀ x ∈ Set.Icc a b, r * F x ≤ deriv F x) :
    F a * Real.exp (r * (b - a)) ≤ F b := by
  let G := fun x => F x * Real.exp (r * (b - x))
  have hg (x : ℝ) : HasDerivAt G
      ((deriv F x - r * F x) * Real.exp (r * (b - x))) x := by
    convert (hF x).hasDerivAt.mul (((hasDerivAt_id' x).const_sub b).const_mul r).exp using 1
    ring
  have hm : MonotoneOn G (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hg x).continuousAt.continuousWithinAt)
      (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hg x).deriv]
    exact mul_nonneg (sub_nonneg.mpr (hd x (interior_subset hx))) (Real.exp_pos _).le
  simpa [G] using hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

/-- On an interval around a median, logistic growth gives exponential bounds
on both tails. [OD14, proof of Thm. 10.29]

**Proof sketch.** Below the median the complementary probability is at least
one half. Above it, apply the same estimate to the reflected complement. -/
private lemma tails {F : ℝ → ℝ} (hF : Differentiable ℝ F)
    {a b t r : ℝ} (hval : ∀ x ∈ Set.Icc a b, F x ∈ Set.Icc (0 : ℝ) 1)
    (hm : MonotoneOn F (Set.Icc 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hat : a ≤ t) (htb : t ≤ b) (ht : F t = 1/2) (hr : 0 ≤ r)
    (hd : ∀ x ∈ Set.Icc a b, 2 * r * F x * (1 - F x) ≤ deriv F x) :
    F a * Real.exp (r * (t - a)) ≤ 1/2 ∧
      (1 - F b) * Real.exp (r * (b - t)) ≤ 1/2 := by
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hat, htb.trans hb⟩
  constructor
  · rw [← ht]
    apply growth hF hat
    intro x hx
    have hx' : x ∈ Set.Icc a b := ⟨hx.1, hx.2.trans htb⟩
    have hle := hm ⟨ha.trans hx.1, hx.2.trans ht'.2⟩ ht' hx.2
    rw [ht] at hle
    nlinarith only [hd x hx', mul_nonneg (mul_nonneg hr (hval _ hx').1) (sub_nonneg.mpr hle)]
  · let G := fun x => 1 - F (-x)
    have hg (x : ℝ) : HasDerivAt G (deriv F (-x)) x := by
      simpa using (((hF (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg).const_sub 1)
    have hgb := growth (F := G) (fun x => (hg x).differentiableAt)
      (neg_le_neg htb) (r := r)
    suffices G (-b) * Real.exp (r * (-t - -b)) ≤ G (-t) by
      simpa only [G, neg_neg, ht, show -t - -b = b - t by ring, show (1:ℝ)-1/2=1/2 by norm_num]
        using this
    apply hgb
    intro x hx
    have hx' : -x ∈ Set.Icc a b := ⟨hat.trans (by linarith [hx.2]), by linarith [hx.1]⟩
    have hle := hm ht' ⟨ha.trans hx'.1, hx'.2.trans hb⟩ (show t ≤ -x by linarith [hx.2])
    rw [(hg x).deriv]
    dsimp [G]
    have h := sub_nonneg.mpr (hval _ hx').2
    rw [ht] at hle
    nlinarith only [hd _ hx', mul_nonneg (mul_nonneg hr h) (sub_nonneg.mpr hle)]

include hp hp' in
private lemma threshold_range (f : BoolCube n → Bool) :
    thresholdCurve f p ∈ Set.Icc (0 : ℝ) 1 := by
  let P := biasedLaw n p hp hp'
  let a := fun x : BoolCube n => if f x then (1 : ℝ) else 0
  have ha : P.expect a = thresholdCurve f p := (thresholdCurve_eq_sum f p).symm
  rw [← ha]
  exact ⟨P.expect_nonneg (fun x => by simp [a]; split <;> norm_num),
    (P.expect_mono (g := fun _ => 1) (fun x => by simp [a]; split <;> norm_num)).trans_eq
      (P.expect_const 1)⟩

/-- On the half-width neighbourhood of a positive median at most one half,
the KKL denominator is bounded by four times its critical scale. [OD14, Thm. 10.29] -/
private lemma critical_scale {t x : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (hx : x ∈ Set.Icc (t/2) (3*t/2)) :
    Real.log (1 / (t/2)) * x * (1-x) ≤ 4 * t * Real.log (1 / t) := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hL := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show 2 ≤ 1/t from (le_div_iff₀ ht).mpr (by linarith))
  have hL' : 0 ≤ Real.log (1/t) := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans hL
  rw [show 1 / (t/2) = 2 * (1/t) by ring, Real.log_mul (by norm_num) (by positivity)]
  calc
    _ ≤ (2 * Real.log (1/t)) * (2*t) * 1 :=
      mul_le_mul (mul_le_mul (by linarith) (by linarith [hx.2]) hx0.le (by positivity))
        (by linarith) (by linarith [hx.2]) (by positivity)
    _ = _ := by ring

/-- The product KKL constant controls both tails with the same exponential
rate throughout the critical window. [OD14, Thm. 10.29]

**Proof sketch.** Use the fixed atom lower bound half the median throughout
the interval. Bound the logarithmic denominator by its critical scale and
integrate the resulting logistic inequality on each side. -/
theorem thresholdCurve_exponential_window :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (f : BoolCube n → Bool) (t η : ℝ),
      2 ≤ n → IsIncreasing f → IsTransitiveSymmetric f → 0 < t → t ≤ 1/2 →
      thresholdCurve f t = 1/2 → 0 ≤ η → η ≤ 1/2 →
      let E := Real.exp (c * Real.log n * η / Real.log (1/t))
      thresholdCurve f (t * (1 - η)) * E ≤ 1/2 ∧
        (1 - thresholdCurve f (t * (1 + η))) * E ≤ 1/2 := by
  obtain ⟨c, hc, hk⟩ := thresholdCurve_kkl
  refine ⟨c/8, by positivity, ?_⟩
  intro n f t η hn hf hs ht ht' hmed hη hη' E
  let a := t * (1 - η)
  let b := t * (1 + η)
  let r := c * Real.log n / (8 * t * Real.log (1/t))
  have hL := Real.log_pos ((one_lt_div ht).mpr (show t < 1 by linarith))
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hN := Real.log_pos hn'
  have ha : t/2 ≤ a := by dsimp [a]; nlinarith
  have hb : b ≤ 3*t/2 := by dsimp [b]; nlinarith
  have hrange (x : ℝ) (hx : x ∈ Set.Icc a b) : thresholdCurve f x ∈ Set.Icc (0 : ℝ) 1 :=
    threshold_range (by linarith [hx.1]) (by linarith [hx.2]) f
  have ea : E = Real.exp (r * (t - a)) := by
    dsimp [E, r, a]; congr 1; field_simp; ring
  have eb : b - t = t - a := by dsimp [a, b]; ring
  rw [ea]
  refine (tails (thresholdCurve_differentiable f hf) hrange (thresholdCurve_monotoneOn f hf)
    (by linarith) (by linarith) (by dsimp [a]; nlinarith) (by dsimp [b]; nlinarith) hmed
    (show 0 ≤ r by dsimp [r]; positivity) ?_).imp_right (by rw [eb]; exact id)
  intro x hx
  have hx' : x ∈ Set.Icc (t/2) (3*t/2) := ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hd := hk n f hn hf hs x (t/2) (by positivity) hx'.1 (by linarith [hx'.2])
  have hD : 0 < Real.log (1 / (t/2)) * x * (1-x) :=
    mul_pos (mul_pos (Real.log_pos ((one_lt_div (by positivity : 0 < t/2)).mpr
      (by linarith))) (by linarith [hx'.1])) (by linarith [hx'.2])
  apply le_of_mul_le_mul_left _ hD
  refine le_trans (mul_le_mul_of_nonneg_right (critical_scale ht ht' hx') ?_) ?_
  · exact mul_nonneg (mul_nonneg (by dsimp [r]; positivity) (hrange x hx).1)
      (sub_nonneg.mpr (hrange x hx).2)
  · convert hd using 1
    dsimp [r]
    field_simp
    ring

/-- The biased law assigns the specified probability to each event. [OD14, §8.4] -/
theorem biasedLaw_prob (A : BoolCube n → Prop) :
    (biasedLaw n p hp hp').prob A = biasedProbability p A := by
  rw [FiniteProduct.prob_eq_expect, biasedProbability_eq_sum]
  rfl

/-- Sign encoding identifies total influence with biased influence. [OD14, §8.4] -/
theorem biasedLaw_totalInfluence (f : BoolCube n → Bool) :
    (biasedLaw n p hp hp').totalInfluence (fun x => if f x then 1 else -1) =
      biasedTotalInfluence p f := by
  rw [FiniteProduct.totalInfluence_eq_sum, biasedTotalInfluence_eq, mul_sum]
  apply sum_congr rfl
  intro i _
  change (biasedLaw n p hp hp').influence i (signOutput f) = _
  rw [influence_pivot hp hp' f, biasedProbability_eq_sum]
  congr 1
  apply sum_congr rfl
  intro x _
  simp only [pivot, bitWeight]
  split_ifs <;> simp_all

/-- A pointwise comparison of the two weighted endpoints along a bit
implies the comparison of expectations. [OD14, §8.4] -/
theorem biasedLaw_compare (i : Fin n) (a b : BoolCube n → ℝ)
    (h : ∀ x : BoolCube n,
      (1-p) * a (update x i false) + p * a (update x i true) ≤
      (1-p) * b (update x i false) + p * b (update x i true)) :
    (biasedLaw n p hp hp').expect a ≤ (biasedLaw n p hp hp').expect b := by
  let P := biasedLaw n p hp hp'
  have pair (g : BoolCube n → ℝ) :
      P.expect g = P.expect (fun x => (1-p)*g (update x i false) + p*g (update x i true)) := by
    change mean p g = mean p _
    apply sum_pair i
    intro x
    simp only [weight_update, update_idem]
    norm_num [bitWeight]
    ring
  rw [pair a, pair b]
  exact P.expect_mono h

end
end BooleanAnalysis.Hypercontractivity
