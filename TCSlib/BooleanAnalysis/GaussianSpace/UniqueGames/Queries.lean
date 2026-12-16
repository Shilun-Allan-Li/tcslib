/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.UniqueGames.Ideal
import TCSlib.BooleanAnalysis.Hypercontractivity.Cube.General.Duality

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# The distribution of the two Max-Cut queries

## Main definitions

* `queryWeight` is the joint law of two negatively correlated cube points.
* `testMass` sums an edge statistic over the corresponding pairs of constraints.

## Main results

The disagreement mass is the ideal score. The mass of identical queries
is small when the Unique Games value is low.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014, §7.3, Ex. 7.30(h), §11.7, Thm. 11.74 and Ex. 11.36.
-/

namespace BooleanAnalysis.GaussianSpace.UniqueGames

open scoped BigOperators
open ThresholdFunctions Hypercontractivity

variable {q : ℕ}

/-- Joint probability of a pair of cube points at correlation −r.
[OD14, Rem. 9.20, §11.7] -/
noncomputable def queryWeight (r : ℝ) (z : BoolCube q × BoolCube q) : ℝ :=
  uniformWeight q * noiseKernel (-r) z.1 z.2

/-- The first query is uniform and the second follows the noise kernel. -/
lemma queryWeight_eq (r : ℝ) (z : BoolCube q × BoolCube q) :
    queryWeight r z = uniformWeight q * noiseKernel (-r) z.1 z.2 := rfl

/-- Each transition probability is bounded by the product of the largest
single-bit probabilities. [OD14, Rem. 9.20] -/
private lemma kernel_bounds {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (x y : BoolCube q) :
    noiseKernel (-r) x y ∈ Set.Icc (0 : ℝ) (((1 + r) / 2) ^ q) := by
  have bit (i : Fin q) : (1 + -r * boolToSign (x i) * boolToSign (y i)) / 2 ∈
      Set.Icc (0 : ℝ) ((1 + r) / 2) := by
    cases x i <;> cases y i <;> rw [Set.mem_Icc] <;>
      simp only [boolToSign_true, boolToSign_false] <;> constructor <;> linarith [hr.1, hr.2]
  rw [noiseKernel.eq_def]
  exact ⟨Finset.prod_nonneg fun i _ => (bit i).1, by
    simpa [div_pow] using Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => (bit i).1) (fun i _ => (bit i).2)⟩

/-- Every pair has nonnegative probability. -/
lemma queryWeight_nonneg {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (z : BoolCube q × BoolCube q) : 0 ≤ queryWeight r z := by
  rw [queryWeight_eq, uniformWeight.eq_def]
  exact mul_nonneg (by positivity) (kernel_bounds hr _ _).1

/-- Complementing the second cube point changes the sign of the correlation.
Hence the negative-correlation transition probabilities also sum to one. -/
private lemma kernel_total {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (x : BoolCube q) :
    ∑ y : BoolCube q, noiseKernel (-r) x y = 1 := by
  rw [← noiseKernel_sum_right hr.1 hr.2 x]
  let flip := Function.Involutive.toPerm (fun y : BoolCube q => fun i => !y i)
    (by intro y; funext i; simp)
  apply Fintype.sum_equiv flip
  intro y
  simp only [noiseKernel.eq_def, show flip y = fun i => !y i from rfl, boolToSign_not,
    mul_neg, neg_mul]

/-- The joint weights have total mass one. -/
lemma queryWeight_total (q : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∑ z : BoolCube q × BoolCube q, queryWeight r z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [queryWeight_eq, ← Finset.mul_sum, kernel_total hr]
  exact expect_const (n := q) 1

/-- Mass contributed by two constraints to an edge statistic evaluated on
their query points. [OD14, §7.3, Ex. 7.30(h)] -/
noncomputable def pairMass (r : ℝ)
    (P : UniqueGameConstraint → UniqueGameConstraint → BoolCube q × BoolCube q → ℝ)
    (e d : UniqueGameConstraint) : ℝ := ∑ z, queryWeight r z * P e d z

/-- The pair mass averages the statistic over all query pairs. -/
lemma pairMass_eq (r : ℝ)
    (P : UniqueGameConstraint → UniqueGameConstraint → BoolCube q × BoolCube q → ℝ)
    (e d : UniqueGameConstraint) : pairMass r P e d = ∑ z, queryWeight r z * P e d z := rfl

/-- Sum the expected statistic over the first constraint, drawing its partner
uniformly from its left star. [OD14, §7.3, Ex. 7.30(h)] -/
noncomputable def testMass (G : List UniqueGameConstraint) (r : ℝ)
    (P : UniqueGameConstraint → UniqueGameConstraint → BoolCube q × BoolCube q → ℝ) : ℝ :=
  ∑ i : Fin G.length, 𝔼 j ∈ star G (G.get i).left, pairMass r P (G.get i) (G.get j)

/-- The test mass counts every first constraint with its multiplicity. -/
lemma testMass_eq (G : List UniqueGameConstraint) (r : ℝ)
    (P : UniqueGameConstraint → UniqueGameConstraint → BoolCube q × BoolCube q → ℝ) :
    testMass G r P =
      ∑ i : Fin G.length, 𝔼 j ∈ star G (G.get i).left, pairMass r P (G.get i) (G.get j) := rfl

/-- The bit read from a right code on the permuted cube point. [OD14, §7.3] -/
noncomputable def answer (c : ℕ → BoolCube q → Bool) (e : UniqueGameConstraint)
    (x : BoolCube q) : Bool := c e.right (fun j => x (permutation q e j))

/-- The permutation maps each right coordinate to a left coordinate. -/
lemma answer_eq (c : ℕ → BoolCube q → Bool) (e : UniqueGameConstraint)
    (x : BoolCube q) : answer c e x = c e.right (fun j => x (permutation q e j)) := rfl

/-- Every constraint belongs to the star at its own left endpoint. -/
lemma star_nonempty (G : List UniqueGameConstraint) (i : Fin G.length) :
    (star G (G.get i).left).Nonempty :=
  ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- For independent choices of two bits, disagreement is determined by
the product of the means of their signs. -/
private lemma average_disagreement {I : Type} (s : Finset I) (hs : s.Nonempty)
    (a b : I → Bool) :
    (𝔼 i ∈ s, 𝔼 j ∈ s, if a i ≠ b j then (1 : ℝ) else 0) =
      (1 - (𝔼 i ∈ s, boolToSign (a i)) * (𝔼 j ∈ s, boolToSign (b j))) / 2 := by
  have flag (x y : Bool) :
      (if x ≠ y then (1 : ℝ) else 0) = (1 - boolToSign x * boolToSign y) / 2 := by
    cases x <;> cases y <;> norm_num [boolToSign_true, boolToSign_false]
  simp only [flag, ← Finset.expect_div, Finset.expect_sub_distrib, Finset.expect_const hs,
    Finset.expect_mul_expect]

/-- The joint noise law computes disagreement from the correlation of signs.
[OD14, Rem. 9.20] -/
private lemma weighted_disagreement {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (f : BooleanFunc q) :
    (∑ z : BoolCube q × BoolCube q, queryWeight r z * ((1 - f z.1 * f z.2) / 2)) =
      (1 - noiseStability (-r) f) / 2 := by
  simp only [← mul_div_assoc, mul_sub, mul_one, ← Finset.sum_div, Finset.sum_sub_distrib,
    queryWeight_total q hr]
  rw [noiseStability_eq, innerProduct_noiseOp_eq_weighted_sum, Fintype.sum_prod_type]
  simp only [queryWeight_eq, Finset.mul_sum, mul_assoc]

/-- The ideal score is the mass of disagreeing pairs of query answers.
[OD14, §7.3, Ex. 7.30(h), §11.7, Thm. 11.74]

**Proof sketch.** Regroup the first constraint into stars. Conditional on a
star and a pair of cube points the two constraints are independent, so their
sign correlation factors. Integrate it with the noise kernel. -/
lemma testMass_cut (G : List UniqueGameConstraint) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (c : ℕ → BoolCube q → Bool) :
    testMass G r (fun e d z => if answer c e z.1 ≠ answer c d z.2 then 1 else 0) =
      idealScore G r c := by
  rw [testMass_eq, idealScore_eq, ← sum_star_mean]
  apply Finset.sum_congr rfl
  intro i _
  have hu := star_nonempty G i
  rw [← weighted_disagreement hr]
  simp only [pairMass_eq, Finset.expect_sum_comm, ← Finset.mul_expect]
  apply Finset.sum_congr rfl
  intro z _
  have he (j : Fin G.length) (hj : j ∈ star G (G.get i).left) :
      (G.get j).left = (G.get i).left := (Finset.mem_filter.mp hj).2
  rw [starMean_eq _ hu, starMean_eq _ hu]
  simp only [← answer_eq]
  rw [← average_disagreement _ hu]
  congr 1
  exact Finset.expect_congr rfl fun j hj => by rw [he j hj]

/-- Allocate a block of cube size to each right vertex. Within a block the
query point determines the offset. [OD14, §11.7, Ex. 11.36] -/
noncomputable def vertex (v : ℕ) (x : BoolCube q) : ℕ :=
  Fintype.card (BoolCube q) * v + (Fintype.equivFin (BoolCube q) x).val

/-- A vertex number is the block start plus the cube index. -/
lemma vertex_eq (v : ℕ) (x : BoolCube q) :
    vertex v x = Fintype.card (BoolCube q) * v + (Fintype.equivFin (BoolCube q) x).val := rfl

/-- Distinct vertex and cube-point pairs get distinct numbers. -/
lemma vertex_injective : Function.Injective (fun p : ℕ × BoolCube q => vertex p.1 p.2) := by
  rintro ⟨u, x⟩ ⟨v, y⟩ h
  simp only [vertex_eq] at h
  have hxy := congrArg (· % Fintype.card (BoolCube q)) h
  simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (Fin.isLt _)] at hxy
  have huv := Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := BoolCube q))
    (Nat.add_right_cancel (h.trans (congrArg (_ + ·) hxy.symm)))
  exact Prod.ext huv ((Fintype.equivFin _).injective (Fin.ext hxy))

/-- The graph vertex queried through a permutation constraint. [OD14, §11.7] -/
noncomputable def query (e : UniqueGameConstraint) (x : BoolCube q) : ℕ :=
  vertex e.right (fun j => x (permutation q e j))

/-- The query uses the right block and the permuted cube index. -/
lemma query_eq (e : UniqueGameConstraint) (x : BoolCube q) :
    query e x = vertex e.right (fun j => x (permutation q e j)) := rfl

/-- For a fixed constraint each point identifies a distinct graph vertex. -/
lemma query_injective (e : UniqueGameConstraint) :
    Function.Injective (query (q := q) e) := by
  intro x y h
  have hp := vertex_injective (a₁ := (e.right, fun j => x (permutation q e j)))
    (a₂ := (e.right, fun j => y (permutation q e j))) h
  funext i
  obtain ⟨j, rfl⟩ := (permutation q e).surjective i
  exact congrFun (congrArg Prod.snd hp) j

/-- With the first query fixed, at most one second point can repeat its vertex.
The largest atom of the transition law bounds that event. [OD14, Ex. 11.36] -/
private lemma collision_bound {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (e d : UniqueGameConstraint) (x : BoolCube q) :
    (∑ y : BoolCube q, if query e x = query d y then noiseKernel (-r) x y else 0) ≤
      ((1 + r) / 2) ^ q := by
  by_cases h : ∃ y : BoolCube q, query e x = query d y
  · obtain ⟨y, hy⟩ := h
    rw [Finset.sum_eq_single y, if_pos hy]
    · exact (kernel_bounds hr x y).2
    · exact fun z _ hz => if_neg (fun h => hz (query_injective d (h.symm.trans hy)))
    · simp
  · simp only [not_exists] at h
    simp only [if_neg (h _), Finset.sum_const_zero]
    exact pow_nonneg (by linarith [hr.1]) _

/-- Removing loops retains at least one minus the largest atom per constraint
pair. [OD14, §11.7, Ex. 11.36] -/
private lemma pair_retained {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (e d : UniqueGameConstraint) :
    1 - ((1 + r) / 2) ^ q ≤ pairMass (q := q) r
      (fun a b z => if query a z.1 ≠ query b z.2 then 1 else 0) e d := by
  rw [pairMass_eq, sub_le_comm]
  nth_rw 1 [← queryWeight_total q hr]
  rw [← Finset.sum_sub_distrib,
    Fintype.sum_prod_type]
  calc
    _ = uniformWeight q * ∑ x : BoolCube q, ∑ y : BoolCube q,
        if query e x = query d y then noiseKernel (-r) x y else 0 := by
      simp only [Finset.mul_sum, queryWeight_eq]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : query e x = query d y <;> simp [h]
    _ ≤ expect (fun _ : BoolCube q => ((1 + r) / 2) ^ q) :=
      expect_mono (f := fun x => ∑ y : BoolCube q,
        if query e x = query d y then noiseKernel (-r) x y else 0) (collision_bound hr e d)
    _ = _ := expect_const _

/-- The total retained mass after removing loops. [OD14, §11.7, Ex. 11.36] -/
lemma testMass_retained (q : ℕ) (G : List UniqueGameConstraint) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.length * (1 - ((1 + r) / 2) ^ q) ≤ testMass (q := q) G r
      (fun e d z => if query e z.1 ≠ query d z.2 then 1 else 0) := by
  rw [testMass_eq]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.le_expect (star_nonempty G i) (fun j _ =>
        pair_retained (q := q) hr (G.get i) (G.get j)))

/-- Every valid nonempty game has value at least 1/(4q). [OD14, §7.3, Ex. 7.27]

**Proof sketch.** Fix the left label and put unit mass on every right label.
Each permutation sends exactly one vote to that label. Apply the two-role
decoding bound and cancel the number of constraints. -/
lemma alphabet_bound [NeZero q] {G : List UniqueGameConstraint}
    (hG : ∀ e ∈ G, e.Valid q) (hn : G ≠ []) : 1 ≤ 4 * q * uniqueGameOptimum q G := by
  have h := weighted_votes_le G (fun e he => (hG e he).1) (fun _ => (0 : Fin q))
    (fun _ _ => 1) (fun _ _ => zero_le_one) (Nat.cast_nonneg (α := ℝ) q) (by simp)
  have hsum (i : Fin G.length) :
      vote (fun _ _ => 1) (G.get i) (0 : Fin q) = 1 :=
    vote_permutation _ (hG _ (List.get_mem _ i)) _
  change (∑ i : Fin G.length, vote (fun _ _ => 1) (G.get i) (0 : Fin q)) ≤ _ at h
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < G.length by
    exact_mod_cast List.length_pos_of_ne_nil hn)
  linarith

/-- A sufficiently low game value forces a small collision probability at
any fixed correlation strictly below one. [OD14, §11.7, Ex. 11.36]

**Proof sketch.** First fix the alphabet size beyond which the geometric bound
is small. Then choose the game tolerance to exclude all smaller alphabets. -/
lemma collision_tolerance {r δ : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {q : ℕ} [NeZero q] {G : List UniqueGameConstraint},
      (∀ e ∈ G, e.Valid q) → G ≠ [] → uniqueGameOptimum q G < ε →
      ((1 + r) / 2) ^ q ≤ δ := by
  obtain ⟨n, h⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 + r) / 2 by linarith [hr.1])
      (by linarith [hr.2])).eventually_lt_const hd)
  refine ⟨1 / (4 * (n + 1 : ℝ)), by positivity, ?_⟩
  intro q _ G hG hn ho
  apply le_of_lt
  apply h
  by_contra! hq
  have hq₀ := NeZero.pos q
  have hlt := (alphabet_bound hG hn).trans_lt
    (mul_lt_mul_of_pos_left ho (by positivity : 0 < 4 * (q : ℝ)))
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (n + 1 : ℝ))] at hlt
  linarith [show (q : ℝ) < n by exact_mod_cast hq]

end BooleanAnalysis.GaussianSpace.UniqueGames
