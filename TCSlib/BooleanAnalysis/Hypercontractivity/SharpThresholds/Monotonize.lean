/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Biased

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Monotonizing locally determined functions

## Main definitions

* `Determined`: agreement on domains of tests active at either input suffices
  for equal output.

## Main results

* Monotonization with a weighted bound on the increase in test coverage.
  This finite version of the shifts of [FM26, §4] uses a two-point choice
  at each coordinate in place of lifting to the continuous cube.

## References

* [FM26] Yuval Filmus and Dor Minzer, *On the Proof of Friedgut's DNF Conjecture*,
  arXiv:2611.40054v1 (2026), §4.
-/

open scoped Classical
namespace BooleanAnalysis.Hypercontractivity
noncomputable section
namespace Shift
open Finset Function
variable {n m : ℕ} (J : Fin m → Finset (Fin n))

/-- Tests determine an output if agreement on domains active on either side
forces equal outputs. This symmetric form of [FM26, Def. 4.12] also applies
to overlapping tests with arbitrary local predicates. -/
def Determined (t : Fin m → BoolCube n → Bool) (h : BoolCube n → Bool) : Prop :=
  ∀ x y, (∀ j, t j x = true ∨ t j y = true → ∀ i ∈ J j, x i = y i) → h x = h y

/-- The agreement condition for determination uses every active domain. -/
theorem determined_iff (t : Fin m → BoolCube n → Bool) (h : BoolCube n → Bool) :
    Determined J t h ↔
    ∀ x y, (∀ j, t j x = true ∨ t j y = true → ∀ i ∈ J j, x i = y i) → h x = h y := Iff.rfl

private def sort (i : Fin n) (b : Bool) (h : BoolCube n → Bool) (x : BoolCube n) : Bool :=
  if x i then h (update x i false) || h (update x i true)
  else if b then h (update x i false) && h (update x i true) else h (update x i false)

private def widen (i : Fin n) (b : Bool) (t : BoolCube n → Bool) (x : BoolCube n) : Bool :=
  if x i || b then t (update x i false) || t (update x i true) else t (update x i false)

private lemma widen_local (i : Fin n) (b : Bool) (t : BoolCube n → Bool) (S : Finset (Fin n))
    (ht : _root_.DependsOn t (S : Set (Fin n))) :
    _root_.DependsOn (widen i b t) (S : Set (Fin n)) := by
  intro x y h
  have he (a : Bool) : t (update x i a) = t (update y i a) := by
    apply ht
    intro j hj
    by_cases hij : j = i
    · subst j; simp
    · simp [hij, h j hj]
  by_cases hi : i ∈ S
  · simp only [widen, he, h i hi]
  · have hy (a : Bool) : t (update y i a) = t y :=
      ht fun j hj => by rw [update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
    simp [widen, he, hy]

private def increasing (S : Finset (Fin n)) (h : BoolCube n → Bool) : Prop :=
  ∀ x y, x ≤ y → (∀ j ∉ S, x j = y j) → h x ≤ h y

private lemma inc (i : Fin n) (b : Bool) (S : Finset (Fin n)) (h : BoolCube n → Bool)
    (hh : increasing S h) :
    increasing (insert i S) (sort i b h) ∧ increasing (insert i S) (widen i b h) := by
  have aux (x y : BoolCube n) (hl : x ≤ y) (he : ∀ j ∉ insert i S, x j = y j) (a : Bool) :
      h (update x i a) ≤ h (update y i a) := by
    apply hh
    · exact update_le_update_iff.mpr ⟨le_rfl, fun j _ => hl j⟩
    intro j hj
    by_cases hji : j = i
    · subst j; simp
    · rw [update_of_ne hji, update_of_ne hji, he j (by simp [hji, hj])]
  have scalar : ∀ a c u v w z : Bool, a ≤ c → u ≤ w → v ≤ z →
      (if a then u || v else if b then u && v else u) ≤
        (if c then w || z else if b then w && z else w) ∧
      (if a || b then u || v else u) ≤ (if c || b then w || z else w) := by
    cases b <;> decide
  constructor <;> intro x y hl he
  · exact (scalar _ _ _ _ _ _ (hl i) (aux x y hl he false) (aux x y hl he true)).1
  · exact (scalar _ _ _ _ _ _ (hl i) (aux x y hl he false) (aux x y hl he true)).2

/-- Widening records every branch read by the shifted output. [FM26, Lem. 4.9]

**Proof sketch.** If the inputs
differ at the shifted bit, agreement excludes every active test involving it.
Consequently even the cross-branch comparisons agree. -/
private lemma determined_sort (i : Fin n) (b : Bool) (t : Fin m → BoolCube n → Bool)
    (h : BoolCube n → Bool) (hd : Determined J t h) :
    Determined J (fun j => widen i b (t j)) (sort i b h) := by
  intro x y he
  have active (j : Fin m) (z : BoolCube n) (a : Bool)
      (ha : a = false ∨ z i = true ∨ b = true) (ht : t j (update z i a) = true) :
      widen i b (t j) z = true := by
    cases a <;> simp [widen, ht] at ha ⊢
    aesop
  have eq (a c : Bool) (ha : a = false ∨ x i = true ∨ b = true)
      (hc : c = false ∨ y i = true ∨ b = true) (hac : a = c ∨ x i ≠ y i) :
      h (update x i a) = h (update y i c) := by
    apply hd
    intro j hj l hl
    have he' := he j (hj.imp (active j x a ha) (active j y c hc)) l hl
    by_cases hli : l = i
    · subst l
      simpa using hac.resolve_right (not_not.mpr he')
    · rw [update_of_ne hli, update_of_ne hli, he']
  have e₀ := eq false false (.inl rfl) (.inl rfl) (.inl rfl)
  by_cases hi : x i = y i
  · by_cases hx : x i = true ∨ b = true
    · have e₁ := eq true true (.inr hx) (.inr (hi ▸ hx)) (.inl rfl)
      simp only [sort, hi, e₀, e₁]
    · simp [sort, ← hi, e₀, not_or.mp hx |>.1, not_or.mp hx |>.2]
  have ex : sort i b h x = h (update y i false) := by
    by_cases hx : x i = true ∨ b = true
    · have ex' := eq true false (.inr hx) (.inl rfl) (.inr hi)
      simp [sort, e₀, ex']
    · simp [sort, e₀, not_or.mp hx |>.1, not_or.mp hx |>.2]
  rw [ex, ← e₀]
  by_cases hy : y i = true ∨ b = true
  · have ey := eq false true (.inl rfl) (.inr hy) (.inr hi)
    simp [sort, ← e₀, ← ey]
  · simp [sort, e₀, not_or.mp hy |>.1, not_or.mp hy |>.2]

variable {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hp2 : p ≤ 1/2)

private def loss (f h : BoolCube n → Bool) (x : BoolCube n) : ℝ :=
  if f x = h x then 0 else 1

private def active (t : BoolCube n → Bool) (x : BoolCube n) : ℝ :=
  if t x then 1 else 0

private lemma average (u v w : BoolCube n → ℝ) (i : Fin n)
    (h : ∀ x : BoolCube n,
      (1-p) * ((1-2*p)*u (update x i false) + p*v (update x i false)) +
        p * ((1-2*p)*u (update x i true) + p*v (update x i true)) ≤
      (1-p) * ((1-p)*w (update x i false)) + p * ((1-p)*w (update x i true))) :
    (1-2*p)*(biasedLaw n p hp hp').expect u + p*(biasedLaw n p hp hp').expect v ≤
      (1-p)*(biasedLaw n p hp hp').expect w := by
  rw [← FiniteProduct.expect_const_mul, ← FiniteProduct.expect_const_mul,
    ← FiniteProduct.expect_const_mul, ← FiniteProduct.expect_add]
  exact biasedLaw_compare hp hp' i _ _ h

/-- With weights `1-2p,p` the shifts preserve or improve error against
a monotone target, checked on each two-point fibre. [FM26, Lem. 4.5] -/
private lemma error (i : Fin n) (f h : BoolCube n → Bool) (hf : Monotone f) :
    (1-2*p)*(biasedLaw n p hp hp').expect (loss f (sort i false h)) +
    p*(biasedLaw n p hp hp').expect (loss f (sort i true h)) ≤
    (1-p)*(biasedLaw n p hp hp').expect (loss f h) := by
  apply average hp hp' _ _ _ i
  intro x
  have hle : f (update x i false) ≤ f (update x i true) :=
    hf (update_le_update_iff'.mpr (by decide))
  simp only [loss, sort, update_idem, update_self]
  cases h₀ : f (update x i false) <;> cases h₁ : f (update x i true) <;>
    cases h (update x i false) <;> cases h (update x i true) <;>
    norm_num [h₀, h₁] at hle ⊢ <;> first | exact False.elim ((by decide : ¬true ≤ false) hle) | nlinarith

include hp2 in
/-- Widening costs a factor at most two on a tested bit. [FM26, Lem. 4.11] -/
private lemma coverage (i : Fin n) (t : BoolCube n → Bool) :
    (1-2*p)*(biasedLaw n p hp hp').expect (active (widen i false t)) +
    p*(biasedLaw n p hp hp').expect (active (widen i true t)) ≤
    (1-p)*(2*(biasedLaw n p hp hp').expect (active t)) := by
  rw [← FiniteProduct.expect_const_mul  _ 2]
  apply average hp hp' _ _ _ i
  intro x
  simp only [active, widen, update_idem, update_self]
  cases t (update x i false) <;> cases t (update x i true) <;> norm_num <;>
    nlinarith [mul_nonneg (show 0 ≤ 1-2*p by linarith) (show 0 ≤ 1-p by linarith)]

private def weight (S : Finset (Fin n)) (j : Fin m) : ℝ := 2 ^ (J j \ S).card

private def cost (S : Finset (Fin n)) (penalty : ℝ) (f h : BoolCube n → Bool)
    (t : Fin m → BoolCube n → Bool) :=
  (biasedLaw n p hp hp').expect (loss f h) +
    penalty * ∑ j, weight J S j * (biasedLaw n p hp hp').expect (active (t j))

include hp2 in
/-- Each test pays for its own widening. [FM26, Lem. 4.11]

**Proof sketch.** A tested bit leaves the unprocessed set, halving the
weight. Outside the domain the test is unchanged by both shifts. -/
private lemma weighted (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    (t : Fin m → BoolCube n → Bool)
    (ht : ∀ j, _root_.DependsOn (t j) (J j : Set (Fin n))) (j : Fin m) :
    let P := biasedLaw n p hp hp'
    (1-2*p)*(weight J (insert i S) j * P.expect (active (widen i false (t j)))) +
      p*(weight J (insert i S) j * P.expect (active (widen i true (t j)))) ≤
      (1-p)*(weight J S j * P.expect (active (t j))) := by
  intro P
  by_cases hj : i ∈ J j
  · have hw : weight J S j = 2 * weight J (insert i S) j := by
      have he : J j \ S = insert i (J j \ insert i S) := by
        ext l; by_cases h : l = i <;> simp [h, hj, hi]
      simp only [weight, he, card_insert_of_notMem (show i ∉ J j \ insert i S by simp), pow_succ']
    rw [hw]
    linarith only [mul_le_mul_of_nonneg_left (coverage hp hp' hp2 i (t j))
      (show 0 ≤ weight J (insert i S) j by simp [weight])]
  · have hw : weight J (insert i S) j = weight J S j := by
      have he : J j \ insert i S = J j \ S := by
        ext l; by_cases h : l = i <;> simp [h, hj]
      rw [weight, weight, he]
    have he (b : Bool) : widen i b (t j) = t j := by
      funext x
      have e (a : Bool) : t j (update x i a) = t j x :=
        ht j fun l hl => by rw [update_of_ne (show l ≠ i by rintro rfl; exact hj hl)]
      simp [widen, e]
    rw [hw, he, he]
    exact le_of_eq (by ring)

include hp2 in
/-- One of the two shifts does not increase the combined error and weighted
test count. Each remaining unprocessed bit in a test carries a factor two,
paying in advance for the widening. [FM26, §4.2–4.3] -/
private lemma step (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    {penalty : ℝ} (hl : 0 ≤ penalty) (f h : BoolCube n → Bool) (hf : Monotone f)
    (t : Fin m → BoolCube n → Bool) (ht : ∀ j, _root_.DependsOn (t j) (J j : Set (Fin n))) :
    ∃ b : Bool, cost J hp hp' (insert i S) penalty f (sort i b h) (fun j => widen i b (t j)) ≤
      cost J hp hp' S penalty f h t := by
  let c := fun b => cost J hp hp' (insert i S) penalty f (sort i b h) (fun j => widen i b (t j))
  have hc : (1-2*p)*c false + p*c true ≤ (1-p)*cost J hp hp' S penalty f h t := by
    have hw := sum_le_sum (s := univ) (fun j _ => weighted J hp hp' hp2 S i hi t ht j)
    simp only [sum_add_distrib, ← mul_sum] at hw
    dsimp only [c, cost]
    linarith only [error hp hp' i f h hf, mul_le_mul_of_nonneg_left hw hl]
  by_cases h₀ : c false ≤ cost J hp hp' S penalty f h t
  · exact ⟨false, h₀⟩
  refine ⟨true, ?_⟩
  change c true ≤ _
  by_contra! h₁
  linarith [mul_le_mul_of_nonneg_left (not_le.mp h₀).le
    (show 0 ≤ 1-2*p by linarith), mul_lt_mul_of_pos_left h₁ hp]

include hp2 in
/-- Shift all coordinates in a finite set without increasing the combined cost.
[FM26, Lem. 4.11]

**Proof sketch.** Induct on the processed set. Each shift preserves determination
and monotonicity on previously processed coordinates. -/
private lemma iterate (S : Finset (Fin n)) {penalty : ℝ} (hl : 0 ≤ penalty)
    (f h : BoolCube n → Bool) (hf : Monotone f)
    (t : Fin m → BoolCube n → Bool) (ht : ∀ j, _root_.DependsOn (t j) (J j : Set (Fin n)))
    (hd : Determined J t h) :
    ∃ (g : BoolCube n → Bool) (u : Fin m → BoolCube n → Bool),
      increasing S g ∧ (∀ j, increasing S (u j)) ∧
      (∀ j, _root_.DependsOn (u j) (J j : Set (Fin n))) ∧ Determined J u g ∧
      cost J hp hp' S penalty f g u ≤ cost J hp hp' ∅ penalty f h t := by
  induction S using Finset.induction_on with
  | empty =>
    have base (v : BoolCube n → Bool) : increasing ∅ v := by
      intro x y _ he
      rw [show x = y from funext fun j => he j (notMem_empty _)]
    exact ⟨h, t, base h, fun j => base _, ht, hd, le_rfl⟩
  | @insert i S hi ih =>
    obtain ⟨g,u,hg,hu,ht',hd',hc⟩ := ih
    obtain ⟨b,hb⟩ := step J hp hp' hp2 S i hi hl f g hf u ht'
    exact ⟨sort i b g, fun j => widen i b (u j), (inc i b S g hg).1,
      fun j => (inc i b S (u j) (hu j)).2,
      fun j => widen_local i b (u j) _ (ht' j), determined_sort J i b u g hd', hb.trans hc⟩

include hp2 in
/-- For arity at most `k`, one can monotonize both the tests and their
output while increasing the test penalty by at most `exp k`. [FM26, §4]

**Proof sketch.** Process the bits in turn. A weighted average over two
shifts pays for error and coverage, so choose the cheaper one. The width
weights at the beginning are bounded exponentially and at the end are one. -/
theorem monotonize {k penalty : ℝ} (hl : 0 ≤ penalty) (hk : ∀ j, ((J j).card : ℝ) ≤ k)
    (f h : BoolCube n → Bool) (hf : Monotone f)
    (t : Fin m → BoolCube n → Bool) (ht : ∀ j, _root_.DependsOn (t j) (J j : Set (Fin n)))
    (hd : Determined J t h) :
    let P := biasedLaw n p hp hp'
    ∃ (g : BoolCube n → Bool) (u : Fin m → BoolCube n → Bool),
      Monotone g ∧ (∀ j, Monotone (u j)) ∧ Determined J u g ∧
      P.prob (fun x => f x ≠ g x) + penalty * ∑ j, P.prob (fun x => u j x = true) ≤
      P.prob (fun x => f x ≠ h x) + penalty * (Real.exp k * ∑ j, P.prob (fun x => t j x = true)) := by
  intro P
  obtain ⟨g,u,hg,hu,_,hd',hc⟩ := iterate J hp hp' hp2 univ hl f h hf t ht hd
  refine ⟨g,u,fun x y hxy => hg x y hxy (by simp),
    fun j x y hxy => hu j x y hxy (by simp), hd', ?_⟩
  have hprob (v : BoolCube n → Bool) :
      P.prob (fun x => f x ≠ v x) = P.expect (loss f v) := by
    rw [P.prob_eq_expect]
    congr 1
    funext x
    by_cases he : f x = v x <;> simp [he, loss]
  have hpact (v : BoolCube n → Bool) :
      P.prob (fun x => v x = true) = P.expect (active v) := by
    rw [P.prob_eq_expect]
    congr 1
    funext x
    by_cases hv : v x = true <;> simp [hv, active]
  simp only [hprob, hpact]
  have he (j : Fin m) : J j \ univ = ∅ := by ext; simp
  simp [cost, weight, he] at hc
  refine hc.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ hl) _)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (P.expect_nonneg fun x => by
    simp only [active]; split <;> norm_num)
  refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1) _).trans ?_
  rw [← Real.exp_nat_mul, mul_one]
  exact Real.exp_le_exp.mpr (hk j)

end Shift
end
end BooleanAnalysis.Hypercontractivity
