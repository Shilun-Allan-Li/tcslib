/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Sparsify
import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Notable

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# From spectral concentration to a pseudo-junta

## Main definitions

We truncate small component values and project back onto the corresponding
orthogonal subspaces before expanding each projection into local terms.

## Main results

* The first moments of the local terms sum to at most an exponential times
  the variance. Applying the sparsification lemma yields a pseudo-junta.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014, May 2021 arXiv edition, §10.5, Theorem 10.47 and Hatami's Theorem.
* [Hat12] Hamed Hatami, *A structure theorem for Boolean functions with small total
  influences*, Annals of Mathematics 176 (2012), 509–533, Theorem 2.6.
-/

open scoped Classical
namespace BooleanAnalysis.Hypercontractivity
noncomputable section
namespace LocalApproximation
open Finset RandomizationAux

universe u
variable {n : ℕ} (P : FiniteProduct.{u} n) (f : P.Point → ℝ)

private def signal (k d : ℝ) (S : Finset (Fin n)) (x : P.Point) : ℝ :=
  if S ≠ ∅ ∧ (S.card : ℝ) ≤ k ∧ d ≤ |P.component S f x| then P.component S f x else 0

private def centered (S : Finset (Fin n)) (x : P.Point) : ℝ :=
  if S = ∅ then 0 else P.component S f x

private lemma project_sum (g : Finset (Fin n) → P.Point → ℝ)
    (S : Finset (Fin n)) (x : P.Point) :
    P.component S (fun y => ∑ T, P.component T (g T) y) x = P.component S (g S) x := by
  rw [P.component_eq_sum]
  have he (U : Finset (Fin n)) :
      P.condExp U (fun y => ∑ T, P.component T (g T) y) x =
        ∑ T, P.condExp U (P.component T (g T)) x := by
    simp only [P.condExp_apply]
    exact P.expect_sum univ (fun T y =>
      P.component T (g T) (fun i => if i ∈ U then x i else y i))
  simp only [he, mul_sum]
  rw [sum_comm]
  simp only [← P.component_eq_sum, component_component, sum_ite_eq, mem_univ, if_true]

/-- Projecting each truncated term back to its own subspace can only reduce
the total squared error. [OD14, §8.3]

**Proof sketch.** Parseval splits the residual into orthogonal components.
Idempotence removes all cross terms. A single projected square is bounded
by the sum of all projected squares. -/
private lemma projection_error (g : Finset (Fin n) → P.Point → ℝ) :
    P.expect (fun x => (f x - P.expect f - ∑ S, P.component S (g S) x)^2) ≤
    P.expect (fun x => ∑ S, (centered P f S x - g S x)^2) := by
  rw [P.parseval, P.expect_sum univ (fun S x => (centered P f S x - g S x)^2)]
  apply sum_le_sum
  intro S _
  rw [P.parseval (fun x => centered P f S x - g S x)]
  refine le_trans ?_ (single_le_sum (f := fun T => P.expect
    (fun x => P.component T (fun y => centered P f S y - g S y) x ^ 2))
      (fun T _ => P.expect_nonneg fun x => sq_nonneg _) (mem_univ S))
  apply P.expect_mono
  intro x
  have hz : (fun _ : P.Point => P.expect f) = P.component ∅ f :=
    funext fun y => (P.component_empty f y).symm
  rw [P.component_sub, P.component_sub, hz, component_component, project_sum,
    P.component_sub]
  by_cases hs : S = ∅
  · subst S
    have hzero : centered P f ∅ = fun y => f y - f y := by funext y; simp [centered]
    simp only [if_true, hzero, P.component_empty, sub_self, P.expect_const, le_refl]
  · have he : centered P f S = P.component S f := by funext y; simp [centered, hs]
    simp [he, hs, component_component]

private def term (k d : ℝ) (i : Finset (Fin n) × Finset (Fin n)) (x : P.Point) : ℝ :=
  if i.2 ⊆ i.1 then (-1 : ℝ) ^ (i.1.card - i.2.card) *
    P.condExp i.2 (signal P f k d i.1) x else 0

private def domain (k : ℝ) (i : Finset (Fin n) × Finset (Fin n)) :=
  if (i.2.card : ℝ) ≤ k then i.2 else ∅

private lemma term_sum (k d : ℝ) (x : P.Point) :
    ∑ i, term P f k d i x = ∑ S, P.component S (signal P f k d S) x := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro S _
  simp only [term, ← sum_filter, P.component_eq_sum]
  rw [show (univ.filter fun T => T ⊆ S) = S.powerset by ext; simp]

private lemma term_zero (k d : ℝ) (S T : Finset (Fin n)) (hs : k < (S.card : ℝ))
    (x : P.Point) : term P f k d (S,T) x = 0 := by
  simp [term, P.condExp_apply, signal, not_le.mpr hs, P.expect_const]

private lemma term_local (k d : ℝ) (i : Finset (Fin n) × Finset (Fin n)) :
    _root_.DependsOn (term P f k d i) (domain k i : Set (Fin n)) := by
  obtain ⟨S,T⟩ := i
  intro x y h
  by_cases hs : (S.card : ℝ) ≤ k
  · by_cases ht : T ⊆ S
    · have hd : domain k (S,T) = T := if_pos ((Nat.cast_le.mpr (card_le_card ht)).trans hs)
      rw [hd] at h
      simp only [term, Sparse.local_cond P T (signal P f k d S) h]
    · simp [term, ht]
  · rw [term_zero P f k d S T (not_le.mp hs), term_zero P f k d S T (not_le.mp hs)]

private lemma signal_cost (k : ℝ) {d : ℝ} (hd : 0 < d) (S : Finset (Fin n)) :
    P.expect (fun x => |signal P f k d S x|) ≤
      (if S = ∅ then 0 else P.expect (fun x => P.component S f x ^ 2)) / d := by
  by_cases hs : S = ∅
  · simp [signal, hs, P.expect_const]
  rw [if_neg hs, div_eq_inv_mul, ← P.expect_const_mul]
  apply P.expect_mono
  intro x
  rw [← div_eq_inv_mul, le_div_iff₀ hd]
  simp only [signal]
  split
  · rename_i h
    exact (mul_le_mul_of_nonneg_left h.2.2 (abs_nonneg _)).trans_eq
      (by rw [← pow_two, sq_abs])
  · simp [sq_nonneg]

/-- The sum of first moments costs at most one factor of two per degree
times variance divided by the amplitude threshold.

**Proof sketch.** Each projection expands over subsets. Conditional averaging
contracts the first moment, and the truncated absolute value is at most the
square divided by the threshold. -/
private lemma term_cost (k : ℝ) {d : ℝ} (hd : 0 < d) :
    ∑ i, P.expect (fun x => |term P f k d i x|) ≤ Real.exp k * (P.variance f / d) := by
  rw [Fintype.sum_prod_type, variance_eq_sum_components, sum_div, mul_sum]
  apply sum_le_sum
  intro S _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (signal_cost P f k hd S) (Real.exp_pos _).le)
  have hpos := P.expect_nonneg (fun x => abs_nonneg (signal P f k d S x))
  by_cases hs : (S.card : ℝ) ≤ k
  · have hc : (S.powerset.card : ℝ) ≤ Real.exp k := by
      rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1) S.card).trans ?_
      rw [← Real.exp_nat_mul, mul_one]
      exact Real.exp_le_exp.mpr hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hpos)
    rw [← nsmul_eq_mul, ← sum_const]
    rw [← sum_subset (subset_univ S.powerset) (f := fun T =>
      P.expect (fun x => |term P f k d (S,T) x|)) (by
        intro T _ hT
        simp [term, mt mem_powerset.mpr hT, P.expect_const])]
    apply sum_le_sum
    intro T hT
    simpa [term, mem_powerset.mp hT, abs_mul] using
      condExp_moment_le P T (signal P f k d S) 1 le_rfl
  · simp only [term_zero P f k d S _ (not_le.mp hs), abs_zero, P.expect_const, sum_const_zero]
    exact mul_nonneg (Real.exp_pos _).le hpos

/-- Within the retained family the only extra losses are small squares.
A nonempty retained set requires at least one notable coordinate.

**Proof sketch.** Bound each omitted term by its original square. In the
retained family a nonzero error is below the amplitude threshold, and the
cover has size at least one. Sum this uniform bound over the family. -/
private lemma discarded (k d : ℝ) (J : Finset (Fin n)) (x : P.Point) :
    (∑ S, (centered P f S x - signal P f k d S x)^2) ≤
    (∑ S : Finset (Fin n), if S ∈ notableFamily J k then 0 else P.component S f x ^ 2) +
      ((notableFamily J k).card : ℝ) * (d^2 * (J.card : ℝ)) := by
  have hc : ((notableFamily J k).card : ℝ) * (d^2 * (J.card : ℝ)) =
      ∑ S : Finset (Fin n), if S ∈ notableFamily J k then d^2 * (J.card : ℝ) else 0 := by
    simp
  rw [hc, ← sum_add_distrib]
  apply sum_le_sum
  intro S _
  by_cases hs : S = ∅
  · simp only [centered, signal, hs, if_true, ne_eq, not_true_eq_false, false_and,
      if_false, sub_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
    split <;> positivity
  simp only [centered, if_neg hs, signal]
  by_cases h : S ∈ notableFamily J k
  · rw [if_pos h, if_pos h, zero_add]
    rw [notableFamily_eq, mem_filter, mem_powerset] at h
    have hj : 1 ≤ (J.card : ℝ) := by
      exact_mod_cast card_pos.mpr ((nonempty_iff_ne_empty.mpr hs).mono h.1)
    split
    · rw [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0)]; positivity
    · rename_i h'
      have hl := lt_of_not_ge (fun he => h' ⟨hs, h.2, he⟩)
      rw [sub_zero]
      refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg d) hj)
      simpa using pow_le_pow_left₀ (abs_nonneg _) hl.le 2
  · rw [if_neg h, if_neg h, add_zero]
    split <;> simp [sq_nonneg]

/-- Truncating small values before orthogonal projection charges only the
original error and the expected count times the squared amplitude threshold.
[OD14, proof of Thm. 10.47] -/
private lemma local_error (k d : ℝ) (J : P.Point → Finset (Fin n))
    (hJ : ∀ x, ((notableFamily (J x) k).card : ℝ) ≤ Real.exp (81*k^2))
    (hc : P.expect (fun x => ((J x).card : ℝ)) ≤ Real.exp (48*k) * P.totalInfluence f) :
    P.expect (fun x => (f x - P.expect f - ∑ i, term P f k d i x)^2) ≤
      P.expect (fun x => ∑ S : Finset (Fin n),
        if S ∈ notableFamily (J x) k then 0 else P.component S f x ^ 2) +
      Real.exp (81*k^2) * (d^2 * (Real.exp (48*k) * P.totalInfluence f)) := by
  simp only [term_sum]
  refine (projection_error P f (signal P f k d)).trans ?_
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (sq_nonneg d)) (Real.exp_pos _).le) _)
  rw [← P.expect_const_mul, ← P.expect_const_mul, ← P.expect_add]
  apply P.expect_mono
  intro x
  exact (discarded P f k d (J x) x).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (hJ x) (by positivity)) _)

/-- Exponential cutoffs absorb the count and fitting costs, each on the
scale of influence divided by the degree cutoff.

**Proof sketch.** Combine the exponential factors and bound both resulting
exponents by minus the cutoff. Its exponential dominates the cutoff itself. -/
private lemma costs {k I ε : ℝ} (hk : 1 ≤ k) (hi : 0 ≤ I) (he : 8*I ≤ k*ε) :
    Real.exp (81*k^2) * (Real.exp (-150*k^2)^2 * (Real.exp (48*k) * I)) ≤ ε/8 ∧
    2 * Real.exp (-160*k^2) * (Real.exp k * (I / Real.exp (-150*k^2))) ≤ ε/4 := by
  have h : Real.exp (-k) * I ≤ ε/8 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    have he' : 0 ≤ ε := nonneg_of_mul_nonneg_right (le_trans (by positivity) he)
      (by linarith : 0 < k)
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp k) he']
  constructor
  · refine le_trans ?_ h
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ hi
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  · calc
      _ = 2 * (Real.exp (-160*k^2 + k - -150*k^2) * I) := by
        rw [Real.exp_sub, Real.exp_add]; ring
      _ ≤ 2 * (Real.exp (-k) * I) := by
        gcongr
        nlinarith
      _ ≤ _ := by linarith

/-- The expected width fits the cubic exponential when the degree cutoff
is at least one. [OD14, §10.5, Hatami's Theorem]

**Proof sketch.** Use no tests and return the sign of the mean. On every
error the deviation from the mean is at least one. -/
private lemma width {k K ε : ℝ} (hk : 1 ≤ k) (hK : k ≤ 8*K/ε)
    (he : ε ≤ 1) :
    k * ε / Real.exp (-160*k^2)^2 ≤ Real.exp ((321 * 8^3) * K^3 / ε^3) := by
  calc
    _ ≤ Real.exp k / Real.exp (-160*k^2)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [Real.add_one_le_exp k]
    _ = Real.exp (k + 320*k^2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; push_cast; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [show (321 * 8^3) * K^3 / ε^3 = 321 * (8*K/ε)^3 by ring]
      nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ k) hK 3,
        mul_le_mul_of_nonneg_right hk (sq_nonneg k)]

/-- A cover with the count and error guarantees of the notable-coordinate
construction gives a pseudo-junta. [OD14, §10.5, Hatami's Theorem]

**Proof sketch.** Suppress small values of nonconstant low-degree components,
then project each remaining term back onto its original subspace. Expanding
these projections gives a sum of local functions. Fit that sum with a penalty
for each nonzero term. The first moment bound controls this penalty, while
Parseval and the expected cover size control the approximation error. -/
theorem with_tests (hf : P.IsBoolean f) {k K ε : ℝ} (hk : 1 ≤ k) (hK : k ≤ 8*K/ε)
    (he : 0 < ε) (he' : ε ≤ 1) (hi : 8 * P.totalInfluence f ≤ k * ε)
    (J : P.Point → Finset (Fin n))
    (hJ : ∀ x, ((notableFamily (J x) k).card : ℝ) ≤ Real.exp (81*k^2))
    (hc : P.expect (fun x => ((J x).card : ℝ)) ≤ Real.exp (48*k) * P.totalInfluence f)
    (herr : P.expect (fun x => ∑ S : Finset (Fin n),
      if S ∈ notableFamily (J x) k then 0 else P.component S f x ^ 2) ≤ 2 * (ε/8)) :
    ∃ h : P.Point → ℝ, P.IsBoolean h ∧
      IsPseudoJunta P h (Real.exp ((321 * 8^3) * K^3 / ε^3)) ∧
      Sparse.Covered P h k (Real.exp ((321 * 8^3) * K^3 / ε^3)) ∧
      P.prob (fun x => f x ≠ h x) ≤ ε := by
  let d := Real.exp (-150*k^2)
  have hd : 0 < d := Real.exp_pos _
  have hi' : 0 ≤ P.totalInfluence f := by
    rw [P.totalInfluence_eq_sum]; exact sum_nonneg fun i _ => P.influence_nonneg i f
  obtain ⟨h₁,h₂⟩ := costs hk hi' hi
  refine Sparse.approximate P (domain k) (term P f k d) (term_local P f k d)
    ?_ (by linarith : 0 ≤ k) (Real.exp_pos (-160*k^2)) f hf (P.expect f) ?_ (width hk hK he')
  · intro i
    simp only [domain]
    split
    · assumption
    · simp; linarith
  · have hcost := (term_cost P f k hd).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (Notable.variance_le_influence P f) hd.le) (Real.exp_pos k).le)
    have hfit := (mul_le_mul_of_nonneg_left hcost
      (by positivity : 0 ≤ 2 * Real.exp (-160*k^2))).trans h₂
    exact (add_le_add ((local_error P f k d J hJ hc).trans (add_le_add herr h₁))
      hfit).trans (by linarith)

/-- A constant sign suffices if the error exceeds either the variance or
one. [OD14, §10.5, Hatami's Theorem]

**Proof sketch.** Use no tests and return the sign of the mean. On every
error the deviation from the mean is at least one. -/
theorem constant (hf : P.IsBoolean f) {ε W : ℝ} (hW : 0 ≤ W)
    (he : P.variance f ≤ ε ∨ 1 ≤ ε) :
    ∃ h : P.Point → ℝ, P.IsBoolean h ∧ IsPseudoJunta P h W ∧
      P.prob (fun x => f x ≠ h x) ≤ ε := by
  let b : ℝ := if 0 ≤ P.expect f then 1 else -1
  refine ⟨fun _ => b, ?_, ?_, ?_⟩
  · intro x; simp only [b]; split <;> simp
  · refine ⟨0, fun _ => ∅, fun _ _ => false, fun _ => b, fun j => Fin.elim0 j,
      fun _ => rfl, ?_⟩
    have hempty (x : P.Point) :
        pseudoJuntaCoordinates (fun _ : Fin 0 => ∅) (fun _ _ => false) x = ∅ := by
      ext i; simp [mem_pseudoJuntaCoordinates_iff]
    simpa only [hempty, card_empty, Nat.cast_zero, P.expect_const] using hW
  rw [P.prob_eq_expect]
  rcases he with h | h
  · rw [P.variance_eq_expect] at h
    refine le_trans (P.expect_mono ?_) h
    intro x
    simp only [b]
    rcases hf x with hx | hx <;> rw [hx] <;> split_ifs <;>
      first
      | contradiction
      | exact sq_nonneg _
      | rw [one_le_sq_iff_one_le_abs, le_abs]; first | left; linarith | right; linarith
  · exact (P.expect_mono (g := fun _ => 1) fun _ => by split <;> norm_num).trans
      ((P.expect_const 1).le.trans h)

end LocalApproximation
end
end BooleanAnalysis.Hypercontractivity
