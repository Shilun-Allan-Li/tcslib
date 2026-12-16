/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Monotonize
import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Sparsify

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Bounded width from local observations

## Main definitions

All formulas use the repository's literal and DNF types.

## Main results

* A monotone output determined by monotone tests has a positive certificate
  at each accepting input. Truncating these certificates bounds DNF width.

## References

* [FM26] Yuval Filmus and Dor Minzer, *On the Proof of Friedgut's DNF Conjecture*,
  arXiv:2611.40054v1 (2026), §4.3.
* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014, May 2021 arXiv edition, §10.5.
-/

open scoped Classical
namespace BooleanAnalysis.Hypercontractivity
noncomputable section
namespace Positive
open Finset
variable {n m : ℕ}

private def clause (S : Finset (Fin n)) : Term n :=
  S.toList.map (fun i => ⟨i, false⟩)

private lemma clause_eval (S : Finset (Fin n)) (x : BoolCube n) :
    Term.eval (clause S) x = true ↔ ∀ i ∈ S, x i = true := by
  have aux (l : List (Fin n)) :
      Term.eval (l.map fun i => ⟨i, false⟩) x = true ↔ ∀ i ∈ l, x i = true := by
    induction l with
    | nil => simp
    | cons i l ih => simp [Term.eval_cons, Literal.eval_positive, ih]
  simpa [clause] using aux S.toList

/-- The disjunction of positive certificates accepts exactly the inputs
containing at least one of them. [OD14, Def. 4.3] -/
private lemma disjunction (F : Finset (Finset (Fin n))) {w : ℕ} (hw : ∀ S ∈ F, S.card ≤ w) :
    ∃ d : DNF n, IsMonotoneDNF d ∧ d.width ≤ w ∧
      ∀ x : BoolCube n, d.eval x = true ↔ ∃ S ∈ F, ∀ i ∈ S, x i = true := by
  refine ⟨⟨F.toList.map clause⟩, ?_, ?_, ?_⟩
  · rw [isMonotoneDNF_iff]
    intro t ht l hl
    obtain ⟨S, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    rfl
  · rw [DNF.width_mk, Depth2.width_le_iff]
    intro t ht
    obtain ⟨S, hs, rfl⟩ := List.mem_map.mp ht
    simpa [clause] using hw S (mem_toList.mp hs)
  · intro x
    simp [List.any_eq_true, clause_eval]

variable (J : Fin m → Finset (Fin n)) (t : Fin m → BoolCube n → Bool)

private def cert (x : BoolCube n) :=
  ((univ.filter fun j => t j x = true).biUnion J).filter (fun i => x i = true)

/-- Keeping just the exposed true bits preserves the output. Indeed lowering
the other bits cannot activate any additional monotone test. [FM26, Claim 4.16] -/
private lemma certifies (g : BoolCube n → Bool) (ht : ∀ j, Monotone (t j))
    (hg : Monotone g) (hd : Shift.Determined J t g) (x y : BoolCube n)
    (h : ∀ i ∈ cert J t x, y i = true) : g x ≤ g y := by
  have he : g x = g (x ⊓ y) := by
    apply (Shift.determined_iff ..).mp hd
    intro j hj i hi
    have hx : t j x = true := hj.elim id fun ha =>
      top_unique (show true ≤ t j x from ha ▸ ht j (show x ⊓ y ≤ x from inf_le_left))
    change x i = x i ⊓ y i
    cases hb : x i
    · simp
    · rw [h i (mem_filter.mpr ⟨mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hx⟩, hi⟩, hb⟩)]
      rfl
  exact he.le.trans (hg inf_le_right)

private lemma size {k : ℝ} (hk : ∀ j, ((J j).card : ℝ) ≤ k) (x : BoolCube n) :
    ((cert J t x).card : ℝ) ≤ k * ∑ j, if t j x then (1 : ℝ) else 0 := by
  refine le_trans (Nat.cast_le.mpr ((card_filter_le _ _).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum, ← sum_filter, mul_sum]
  exact sum_le_sum fun i _ => by simpa using hk i

variable {p : ℝ} (hp : 0 < p) (hp' : p < 1)

/-- The DNF of all certificates below the width bound makes an additional
error only at inputs with too many active tests. [FM26, Claims 4.16–4.17]

**Proof sketch.** Every kept certificate implies acceptance by monotonicity.
Conversely each accepting input supplies its own certificate, which is omitted
only if its size exceeds the bound. Charge that event to the sum of test sizes. -/
private lemma truncate {w k : ℝ} (hw : 0 < w) (hk : ∀ j, ((J j).card : ℝ) ≤ k)
    (f g : BoolCube n → Bool) (hg : Monotone g) (ht : ∀ j, Monotone (t j))
    (hd : Shift.Determined J t g) :
    let P := biasedLaw n p hp hp'
    ∃ d : DNF n, IsMonotoneDNF d ∧ d.width ≤ ⌈w⌉₊ ∧
      P.prob (fun x => f x ≠ d.eval x) ≤ P.prob (fun x => f x ≠ g x) +
        k/w * ∑ j, P.prob (fun x => t j x = true) := by
  intro P
  let A := univ.filter (fun x : BoolCube n => g x = true ∧ ((cert J t x).card : ℝ) ≤ w)
  obtain ⟨d, hm, hwidth, he⟩ := disjunction (A.image (cert J t)) (w := ⌈w⌉₊) (by
    intro S hS
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
    exact_mod_cast (mem_filter.mp hx).2.2.trans (Nat.le_ceil w))
  refine ⟨d, hm, hwidth, ?_⟩
  have hgood (x : BoolCube n) (hx : ((cert J t x).card : ℝ) ≤ w) : g x = d.eval x := by
    apply Bool.eq_iff_iff.mpr
    rw [he]
    constructor
    · intro ha
      exact ⟨cert J t x, mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ x, ha, hx⟩),
        fun i hi => (mem_filter.mp hi).2⟩
    · rintro ⟨S,hS,hx'⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hS
      exact top_unique (((mem_filter.mp hy).2.1.ge).trans
        (certifies J t g ht hg hd y x hx'))
  let a := fun j (x : BoolCube n) => if t j x then (1:ℝ) else 0
  have ha (j : Fin m) : P.prob (fun x => t j x = true) = P.expect (a j) := by
    rw [P.prob_eq_expect]; congr 1; funext x
    by_cases h : t j x = true <;> simp [a, h]
  simp only [ha]
  rw [P.prob_eq_expect, P.prob_eq_expect, ← P.expect_sum univ a, ← P.expect_const_mul,
    ← P.expect_add]
  apply P.expect_mono
  intro x
  have hcost : ((cert J t x).card : ℝ) / w ≤ k/w * ∑ j, a j x := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (size J t hk x) hw.le
  by_cases hx : ((cert J t x).card : ℝ) ≤ w
  · rw [hgood x hx]
    exact le_add_of_nonneg_right ((by positivity : 0 ≤ ((cert J t x).card : ℝ) / w).trans hcost)
  · have h1 := (one_le_div hw).mpr (not_le.mp hx).le
    split_ifs <;> linarith

/-- A sparse local approximation of an increasing Boolean function under
bias at most one half gives a monotone DNF. [FM26, §4.3]

**Proof sketch.** Convert the approximating signs to bits and monotonize the
tests and output together. Penalize each active test at the ratio of arity to
width, so that truncating certificates fits the resulting error budget. -/
theorem of_tests (hp2 : p ≤ 1/2) (f : BoolCube n → Bool) (hf : Monotone f)
    {k W ε : ℝ} (hk : 0 < k) (hw : 0 < W) (he : 0 < ε)
    (h : (biasedLaw n p hp hp').Point → ℝ)
    (hc : Sparse.Covered (biasedLaw n p hp hp') h k W)
    (herr : (biasedLaw n p hp hp').prob
      (fun x => (if f x then (1 : ℝ) else -1) ≠ h x) ≤ ε/2) :
    ∃ d : DNF n, IsMonotoneDNF d ∧ d.width ≤ ⌈Real.exp k * W / (ε/2)⌉₊ ∧
      biasedProbability p (fun x => f x ≠ d.eval x) ≤ ε := by
  let P := biasedLaw n p hp hp'
  let w := Real.exp k * W / (ε/2)
  have hw' : 0 < w := by dsimp [w]; positivity
  obtain ⟨m,J,A,hJ,hA,hd,hcount⟩ := (Sparse.covered_iff ..).mp hc
  let u := fun j (x : BoolCube n) => decide (A j x)
  let g := fun x : BoolCube n => decide (h x = 1)
  have hu : ∀ j, _root_.DependsOn (u j) (J j : Set (Fin n)) := by
    intro j x y hxy
    simp only [u, hA j hxy]
  have hg : Shift.Determined J u g := by
    rw [Shift.determined_iff]
    intro x y hxy
    simp only [u, decide_eq_true_eq] at hxy
    simp only [g, hd x y hxy]
  obtain ⟨b,v,hb,hv,hdet,hc'⟩ :=
    Shift.monotonize J hp hp' hp2 (by positivity : 0 ≤ k/w) hJ f g hf u hu hg
  obtain ⟨d,hpos,hwidth,he'⟩ := truncate J v hp hp' hw' hJ f b hb hv hdet
  refine ⟨d,hpos,hwidth,?_⟩
  rw [← biasedLaw_prob hp hp']
  refine he'.trans (hc'.trans ?_)
  have hprob : P.prob (fun x => f x ≠ g x) ≤ ε/2 := by
    rw [P.prob_eq_expect] at herr ⊢
    refine le_trans (P.expect_mono ?_) herr
    intro x
    by_cases hx : (if f x then (1:ℝ) else -1) = h x
    · cases hb : f x <;> norm_num [g, ← hx, hb]
    · rw [if_pos hx]; split <;> norm_num
  simp only [u, decide_eq_true_eq]
  refine le_trans (add_le_add hprob (show _ ≤ ε/2 from ?_)) (by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ hw']
  calc
    _ = Real.exp k * (k * ∑ j, P.prob (A j)) := by ring
    _ ≤ Real.exp k * W := mul_le_mul_of_nonneg_left hcount (Real.exp_pos _).le
    _ = _ := by dsimp [w]; field_simp

end Positive
end
end BooleanAnalysis.Hypercontractivity
