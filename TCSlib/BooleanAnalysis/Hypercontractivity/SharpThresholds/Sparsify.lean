/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Definitions

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Sparsifying sums of local functions

## Main definitions

We work with sums of real functions determined by small sets of coordinates.

## Main results

* A sum with bounded aggregate first moment can be rounded to a pseudo-junta.
  This is a deterministic penalized least-squares argument for the local
  approximation step in Hatami's theorem.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014, May 2021 arXiv edition, §10.5, Hatami's Theorem and Exercise 10.39.
* [Hat12] Hamed Hatami, *A structure theorem for Boolean functions with small total
  influences*, Annals of Mathematics 176 (2012), 509–533, Theorem 2.6.
-/

open scoped Classical
namespace BooleanAnalysis.Hypercontractivity
noncomputable section
namespace Sparse
open Finset

universe u
variable {n : ℕ} (P : FiniteProduct.{u} n)

private def charge (b : ℝ) : ℝ := if b = 0 then 0 else 1

private lemma charge_nonneg (b : ℝ) : 0 ≤ charge b := by
  simp only [charge]; split <;> norm_num

private def fit (δ q : ℝ) : ℝ := if |q| ≤ δ then 0 else q

/-- Fitting a scalar with a fixed participation cost gives the clipped square
loss. The clipped square is `2δ`-Lipschitz. -/
private lemma fit_le {δ : ℝ} (hδ : 0 < δ) (q a : ℝ) :
    (q - fit δ q)^2 + δ^2 * charge (fit δ q) ≤ (q-a)^2 + 2*δ*|a| := by
  have h₁ : (q - fit δ q)^2 + δ^2 * charge (fit δ q) ≤ δ^2 := by
    simp only [fit, charge]
    split_ifs <;> first | contradiction | nlinarith [sq_abs q, abs_nonneg q]
  have h₂ : (q - fit δ q)^2 + δ^2 * charge (fit δ q) ≤ q^2 := by
    simp only [fit, charge]
    split_ifs <;> first | contradiction | nlinarith [sq_abs q, abs_nonneg q]
  rcases le_total δ |q-a| with h | h
  · exact h₁.trans (by nlinarith [sq_abs (q-a), mul_nonneg hδ.le (abs_nonneg a)])
  rcases le_total δ |q| with hq | hq
  · refine h₁.trans ?_
    have ht := abs_sub_abs_le_abs_sub q (q-a)
    rw [sub_sub_cancel] at ht
    nlinarith [sq_abs (q-a), mul_le_mul_of_nonneg_left
      (show δ - |q-a| ≤ |a| by linarith) hδ.le, sq_nonneg (δ - |q-a|)]
  · refine h₂.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hq (abs_nonneg a),
      le_abs_self (q*a), abs_mul q a, sq_nonneg a]

/-- Conditional expectations depend only on the fixed coordinates. -/
theorem local_cond (T : Finset (Fin n)) (f : P.Point → ℝ) :
    _root_.DependsOn (P.condExp T f) (T : Set (Fin n)) := by
  intro x y h
  rw [P.condExp_apply, P.condExp_apply]
  congr 1
  funext z
  congr 1
  funext i
  split
  · exact h i (by assumption)
  · rfl

private lemma paired (T : Finset (Fin n)) (r g : P.Point → ℝ)
    (hg : _root_.DependsOn g (T : Set (Fin n))) :
    P.expect (fun x => r x * g x) = P.expect (fun x => P.condExp T r x * g x) := by
  have he : P.condExp T g = g := by
    funext x
    rw [P.condExp_apply, ← P.expect_const (g x)]
    congr 1
    funext y
    exact hg (fun i hi => if_pos hi)
  rw [← P.condExp_selfAdjoint, he]

private lemma expand (r g : P.Point → ℝ) :
    P.expect (fun x => (r x - g x)^2) = P.expect (fun x => r x ^ 2) +
      (-2) * P.expect (fun x => r x * g x) + P.expect (fun x => g x ^ 2) := by
  rw [← P.expect_const_mul, ← P.expect_add, ← P.expect_add]
  congr 1
  funext x
  ring

/-- Fit one local term against an arbitrary residual. Self-adjointness
lets us compare the losses using just the conditional mean. -/
private lemma fit_term (T : Finset (Fin n)) (r a : P.Point → ℝ)
    (ha : _root_.DependsOn a (T : Set (Fin n))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : P.Point → ℝ, _root_.DependsOn g (T : Set (Fin n)) ∧
      P.expect (fun x => (r x - g x)^2) + δ^2 * P.expect (fun x => charge (g x)) ≤
      P.expect (fun x => (r x - a x)^2) + 2*δ * P.expect (fun x => |a x|) := by
  let g := fun x => fit δ (P.condExp T r x)
  have hg : _root_.DependsOn g (T : Set (Fin n)) :=
    fun _ _ h => congrArg (fit δ) (local_cond P T r h)
  refine ⟨g, hg, ?_⟩
  have h := P.expect_mono (fun x => fit_le hδ (P.condExp T r x) (a x))
  rw [P.expect_add, P.expect_add, P.expect_const_mul, P.expect_const_mul,
    expand P (P.condExp T r) g, expand P (P.condExp T r) a] at h
  rw [expand, expand, paired P T r g hg, paired P T r a ha]
  linarith

variable {ι : Type*} (T : ι → Finset (Fin n)) (a : ι → P.Point → ℝ)

/-- Round a sum one term at a time, charging the extra loss and participation
cost to the first moment of the term being replaced.

**Proof sketch.** Remove one term from the target, round the others by induction,
then fit the removed term to the residual of the rounded sum. -/
private lemma fit_sum (ha : ∀ i, _root_.DependsOn (a i) (T i : Set (Fin n)))
    {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) (f : P.Point → ℝ) :
    ∃ g : ι → P.Point → ℝ, (∀ i, _root_.DependsOn (g i) (T i : Set (Fin n))) ∧
      P.expect (fun x => (f x - ∑ i ∈ s, g i x)^2) +
        δ^2 * ∑ i ∈ s, P.expect (fun x => charge (g i x)) ≤
      P.expect (fun x => (f x - ∑ i ∈ s, a i x)^2) +
        2*δ * ∑ i ∈ s, P.expect (fun x => |a i x|) := by
  induction s using Finset.induction_on generalizing f with
  | empty => exact ⟨a, ha, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g, hg, h⟩ := ih (fun x => f x - a i x)
    obtain ⟨b, hb, hb'⟩ := fit_term P (T i) (fun x => f x - ∑ j ∈ s, g j x) (a i) (ha i) hδ
    refine ⟨Function.update g i b, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j; simpa using hb
      · rw [Function.update_of_ne hj]; exact hg j
    have he (x : P.Point) : ∑ j ∈ s, Function.update g i b j x = ∑ j ∈ s, g j x :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    have hc : ∑ j ∈ s, P.expect (fun x => charge (Function.update g i b j x)) =
        ∑ j ∈ s, P.expect (fun x => charge (g j x)) :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    simp only [sum_insert hi, Function.update_self, he, hc, ← sub_sub]
    simp only [sub_right_comm _ (b _)] -- match the residual in the one-term bound
    rw [show (fun x => (f x - a i x - ∑ j ∈ s, g j x)^2) =
        (fun x => (f x - (∑ j ∈ s, g j x) - a i x)^2) by funext x; rw [sub_right_comm]] at h
    linarith

variable [Fintype ι]

private def rounded (b : ℝ) : ℝ := if 0 ≤ b then 1 else -1

/-- Reading the supports of nonzero summands suffices to compute the rounded
sum. [OD14, Ex. 10.39]

**Proof sketch.** A term nonzero at either input has all its coordinates
recorded there, so equal observations imply equal values. The union bound
charges at most the size of its support to each active term. -/
private lemma observe (b : ℝ) (g : ι → P.Point → ℝ)
    (hg : ∀ i, _root_.DependsOn (g i) (T i : Set (Fin n)))
    {k : ℝ} (hk : ∀ i, ((T i).card : ℝ) ≤ k) :
    IsPseudoJunta P (fun x => rounded (b + ∑ i, g i x))
      (k * ∑ i, P.expect (fun x => charge (g i x))) := by
  let e := (Fintype.equivFin ι).symm
  let J := fun j => T (e j)
  let t := fun j x => decide (g (e j) x ≠ 0)
  let obs := pseudoJuntaObservation P J t
  have agree {x y} (h : obs x = obs y) (i : ι) (hi : g i x ≠ 0) : g i x = g i y := by
    apply hg i
    intro l hl
    apply pseudoJuntaObservation_agree h
    rw [mem_pseudoJuntaCoordinates_iff]
    exact ⟨e.symm i, by simp [t, hi], by simpa [J] using hl⟩
  have hfac : Function.FactorsThrough (fun x => rounded (b + ∑ i, g i x)) obs := by
    intro x y h
    apply congrArg rounded
    apply congrArg (b + ·)
    apply sum_congr rfl
    intro i _
    by_cases hx : g i x = 0
    · by_cases hy : g i y = 0
      · exact hx.trans hy.symm
      · exact (agree h.symm i hy).symm
    · exact agree h i hx
  obtain ⟨G, hG⟩ := (Function.factorsThrough_iff _).mp hfac
  refine ⟨_, J, t, G, ?_, congrFun hG, ?_⟩
  · intro j x y h
    simp only [t, hg (e j) h]
  rw [← P.expect_sum univ (fun i x => charge (g i x)), ← P.expect_const_mul]
  apply P.expect_mono
  intro x
  let U := fun i => if g i x = 0 then ∅ else T i
  have hsub : pseudoJuntaCoordinates J t x ⊆ univ.biUnion U := by
    intro l hl
    obtain ⟨j, hj, hj'⟩ := (mem_pseudoJuntaCoordinates_iff _ _ _ _).mp hl
    exact mem_biUnion.mpr ⟨e j, mem_univ _, by simpa [U, of_decide_eq_true hj] using hj'⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : g i x = 0 <;> simp [U, hi, charge, hk i]

/-- A function has a cover by tests of arity at most `k` when changing its
value requires changing an active test's input. The expected number of tests
firing, multiplied by `k`, is at most `W`. [OD14, Ex. 10.39] -/
def Covered (h : P.Point → ℝ) (k W : ℝ) : Prop :=
  ∃ (m : ℕ) (J : Fin m → Finset (Fin n)) (t : Fin m → P.Point → Prop),
    (∀ j, ((J j).card : ℝ) ≤ k) ∧
    (∀ j, _root_.DependsOn (t j) (J j : Set (Fin n))) ∧
    (∀ x y, (∀ j, t j x ∨ t j y → ∀ i ∈ J j, x i = y i) → h x = h y) ∧
    k * ∑ j, P.prob (t j) ≤ W

/-- A cover consists of bounded local tests, agreement on their active
domains, and a bound on the expected number firing. -/
theorem covered_iff (h : P.Point → ℝ) (k W : ℝ) : Covered P h k W ↔
  ∃ (m : ℕ) (J : Fin m → Finset (Fin n)) (t : Fin m → P.Point → Prop),
    (∀ j, ((J j).card : ℝ) ≤ k) ∧
    (∀ j, _root_.DependsOn (t j) (J j : Set (Fin n))) ∧
    (∀ x y, (∀ j, t j x ∨ t j y → ∀ i ∈ J j, x i = y i) → h x = h y) ∧
    k * ∑ j, P.prob (t j) ≤ W := Iff.rfl

/-- The active terms give a cover with the same charge bound.

**Proof sketch.** Index the tests by a finite ordinal. A term nonzero on either
input depends only on its recorded domain. Terms zero on both sides agree too.
Reindexing the sum identifies the expected test count with the total charge. -/
private lemma cover (b : ℝ) (g : ι → P.Point → ℝ)
    (hg : ∀ i, _root_.DependsOn (g i) (T i : Set (Fin n)))
    {k W : ℝ} (hk : ∀ i, ((T i).card : ℝ) ≤ k)
    (hw : k * ∑ i, P.expect (fun x => charge (g i x)) ≤ W) :
    Covered P (fun x => rounded (b + ∑ i, g i x)) k W := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, fun j => T (e j), fun j x => g (e j) x ≠ 0, fun j => hk _, ?_, ?_, ?_⟩
  · intro j x y h
    exact congrArg (fun a : ℝ => a ≠ 0) (hg (e j) h)
  · intro x y h
    apply congrArg rounded
    apply congrArg (b + ·)
    apply sum_congr rfl
    intro i _
    by_cases hi : g i x ≠ 0 ∨ g i y ≠ 0
    · apply hg i
      simpa using h (e.symm i) (by simpa using hi)
    · push Not at hi
      exact hi.1.trans hi.2.symm
  · rw [← Equiv.sum_comp e (fun i => P.expect (fun x => charge (g i x)))] at hw
    refine le_trans (le_of_eq ?_) hw
    simp only [P.prob_eq_expect, charge]
    congr 1
    apply sum_congr rfl
    intro j _
    congr 1
    funext x
    by_cases h : g (e j) x = 0 <;> simp [h]

/-- A local approximation with aggregate first moment `L` and squared error
`e` yields a pseudo-junta with error at most `e + 2δL` and expected width at
most `k(e + 2δL)/δ²`. This quantitative rounding step is used for
[OD14, §10.5, Hatami's Theorem].

**Proof sketch.** Fit each local term with participation penalty `δ²`. The
total loss bounds the number of active terms in expectation. Record their
domains and round the resulting sum to the nearest sign. -/
theorem approximate (ha : ∀ i, _root_.DependsOn (a i) (T i : Set (Fin n)))
    {k δ ε W : ℝ} (hk : ∀ i, ((T i).card : ℝ) ≤ k) (hk' : 0 ≤ k) (hδ : 0 < δ)
    (f : P.Point → ℝ) (hf : P.IsBoolean f) (b : ℝ)
    (he : P.expect (fun x => (f x - b - ∑ i, a i x)^2) +
      2*δ * ∑ i, P.expect (fun x => |a i x|) ≤ ε) (hw : k * ε / δ^2 ≤ W) :
    ∃ h : P.Point → ℝ, P.IsBoolean h ∧ IsPseudoJunta P h W ∧ Covered P h k W ∧
      P.prob (fun x => f x ≠ h x) ≤ ε := by
  obtain ⟨g, hg, hfit⟩ := fit_sum P T a ha hδ univ (fun x => f x - b)
  have hcost := hfit.trans he
  have hW : k * ∑ i, P.expect (fun x => charge (g i x)) ≤ W := by
    refine le_trans ?_ hw
    rw [le_div_iff₀ (by positivity), mul_assoc, mul_comm _ (δ^2)]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (P.expect_nonneg fun _ => sq_nonneg _)).trans hcost) hk'
  refine ⟨fun x => rounded (b + ∑ i, g i x), ?_, ?_, cover P T b g hg hk hW, ?_⟩
  · intro x; simp only [rounded]; split <;> simp
  · obtain ⟨m, J, t, G, ht, hG, hK⟩ := observe P T b g hg hk
    exact ⟨m, J, t, G, ht, hG, hK.trans hW⟩
  rw [P.prob_eq_expect]
  refine le_trans ?_ ((le_add_of_nonneg_right (mul_nonneg (sq_nonneg δ)
    (sum_nonneg fun i _ => P.expect_nonneg fun x => charge_nonneg (g i x)))).trans hcost)
  apply P.expect_mono
  intro x
  simp only [rounded]
  rcases hf x with hx | hx <;> rw [hx] <;> split_ifs <;>
    first
    | contradiction
    | exact sq_nonneg _
    | rw [one_le_sq_iff_one_le_abs, le_abs]; first | left; linarith | right; linarith

end Sparse
end
end BooleanAnalysis.Hypercontractivity
