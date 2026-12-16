/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.UniqueGames.Rounding

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Emitting a loop-free edge list for the two-query test

## Main definitions

* `edgeBlock` emits the queries for a pair of constraints.
* `testEdges` assembles the blocks for all ordered pairs at the same left vertex.

## Main results

The edge list has no loops. Its length and cut counts are the corresponding
integer tallies.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014, §7.3, Ex. 7.30(h), §11.7, Thm. 11.74 and Ex. 11.36.
-/

namespace BooleanAnalysis.GaussianSpace.UniqueGames

open scoped BigOperators
open ThresholdFunctions Hypercontractivity

variable {q : ℕ}

/-- The left degree equals the number of matching rows, with repetitions. -/
lemma star_card (G : List UniqueGameConstraint) (u : ℕ) :
    (star G u).card = (G.filter fun e => e.left == u).length := by
  have h := sum_flags G (fun e => e.left == u)
  simpa [star_eq] using h

/-- An edge is emitted with the prescribed multiplicity unless it is a loop.
[OD14, §11.7, Ex. 11.36] -/
noncomputable def edgeBlock (m d : ℕ) (k : BoolCube q × BoolCube q → ℕ)
    (e a : UniqueGameConstraint) : List (ℕ × ℕ) :=
  Finset.univ.toList.flatMap fun z : BoolCube q × BoolCube q =>
    if query e z.1 ≠ query a z.2 then
      List.replicate (copies m d (k z)) (query e z.1, query a z.2)
    else []

/-- Each query pair supplies a run of equal edges or the empty list. -/
lemma edgeBlock_eq (m d : ℕ) (k : BoolCube q × BoolCube q → ℕ)
    (e a : UniqueGameConstraint) :
    edgeBlock m d k e a = Finset.univ.toList.flatMap fun z : BoolCube q × BoolCube q =>
      if query e z.1 ≠ query a z.2 then
        List.replicate (copies m d (k z)) (query e z.1, query a z.2)
      else [] := rfl

/-- The unweighted Max-Cut instance for a fixed integer table. Iterate over
all ordered pairs of constraints with equal left endpoints.
[OD14, §7.3, Ex. 7.30(h), §11.7, Ex. 11.36] -/
noncomputable def testEdges (k : BoolCube q × BoolCube q → ℕ)
    (G : List UniqueGameConstraint) : List (ℕ × ℕ) :=
  G.flatMap fun e => G.flatMap fun a =>
    if a.left = e.left then edgeBlock G.length (star G e.left).card k e a else []

/-- The block for a matching pair uses the degree of its common endpoint. -/
lemma testEdges_eq (k : BoolCube q × BoolCube q → ℕ) (G : List UniqueGameConstraint) :
    testEdges k G = G.flatMap fun e => G.flatMap fun a =>
      if a.left = e.left then edgeBlock G.length (star G e.left).card k e a else [] := rfl

/-- Every emitted edge has distinct endpoints. -/
lemma testEdges_loopFree (k : BoolCube q × BoolCube q → ℕ) (G : List UniqueGameConstraint) :
    ∀ b ∈ testEdges k G, b.1 ≠ b.2 := by
  rw [testEdges_eq]
  intro b hb
  obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hb
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp he
  split at ha
  · rw [edgeBlock_eq] at ha
    obtain ⟨z, _, hz⟩ := List.mem_flatMap.mp ha
    split at hz
    · next h =>
      rw [(List.mem_replicate.mp hz).2]
      exact h
    · contradiction
  · contradiction

/-- Filtering a concatenation counts the selected entries in each block. -/
private lemma filter_count {α β : Type} (xs : List α) (f : α → List β) (p : β → Bool) :
    (((xs.flatMap f).filter p).length : ℝ) =
      (xs.map fun x => (((f x).filter p).length : ℝ)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Index the count by the positions of the outer list. -/
private lemma filter_count_fin {α β : Type} (xs : List α) (f : α → List β) (p : β → Bool) :
    (((xs.flatMap f).filter p).length : ℝ) =
      ∑ i : Fin xs.length, (((f (xs.get i)).filter p).length : ℝ) := by
  rw [filter_count, ← Fin.sum_ofFn]
  conv_lhs => rw [← List.ofFn_get xs, List.map_ofFn]
  rfl

/-- Filtering an edge block retains exactly the multiplicities of accepted
non-loop queries. -/
private lemma edgeBlock_count (m d : ℕ) (k : BoolCube q × BoolCube q → ℕ)
    (e a : UniqueGameConstraint) (p : ℕ × ℕ → Bool) :
    (((edgeBlock m d k e a).filter p).length : ℝ) =
      blockCount m d k (fun b c z =>
        decide (query b z.1 ≠ query c z.2) && p (query b z.1, query c z.2)) e a := by
  rw [edgeBlock_eq, filter_count, Finset.sum_map_toList, blockCount_eq]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : query e z.1 = query a z.2 <;> simp [h, List.filter_replicate]
  split <;> simp

/-- The number of emitted edges passing a predicate equals its tally after
excluding loops. [OD14, §11.7, Ex. 11.36]

**Proof sketch.** Count first by positions in both copies of the constraint
list. Filtering the second index by the common endpoint gives the star sum. -/
lemma testEdges_count (k : BoolCube q × BoolCube q → ℕ) (G : List UniqueGameConstraint)
    (p : ℕ × ℕ → Bool) :
    (((testEdges k G).filter p).length : ℝ) = tally G k (fun e a z =>
      decide (query e z.1 ≠ query a z.2) && p (query e z.1, query a z.2)) := by
  rw [testEdges_eq, filter_count_fin, tally_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [filter_count_fin]
  conv_rhs => arg 1; rw [star_eq]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split
  · exact edgeBlock_count _ _ _ _ _ _
  · simp

/-- The length counts all non-loop queries. -/
lemma testEdges_length (k : BoolCube q × BoolCube q → ℕ) (G : List UniqueGameConstraint) :
    ((testEdges k G).length : ℝ) =
      tally G k (fun e a z => decide (query e z.1 ≠ query a z.2)) := by
  simpa using testEdges_count k G (fun _ => true)

/-- For a cut, removing loops does not affect the number of disagreements. -/
lemma testEdges_cut (k : BoolCube q × BoolCube q → ℕ) (G : List UniqueGameConstraint)
    (f : ℕ → Bool) :
    (((testEdges k G).filter fun b => f b.1 ≠ f b.2).length : ℝ) =
      tally G k (fun e a z => decide (f (query e z.1) ≠ f (query a z.2))) := by
  rw [testEdges_count]
  congr 1
  funext e a z
  by_cases h : query e z.1 = query a z.2 <;> simp [h]

/-- The retained mass cannot exceed the input constraint count. -/
private lemma retained_le (q : ℕ) (G : List UniqueGameConstraint) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    testMass (q := q) G r (fun e d z => if query e z.1 ≠ query d z.2 then 1 else 0) ≤
      G.length := by
  rw [testMass_eq]
  calc
    _ ≤ ∑ _ : Fin G.length, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.expect_le (star_nonempty G i)
      intro j _
      rw [pairMass_eq]
      refine le_trans ?_ (queryWeight_total q hr).le
      exact Finset.sum_le_sum fun z _ => mul_le_of_le_one_right (queryWeight_nonneg hr z)
        (by split <;> norm_num)
    _ = _ := by simp

/-- For a fixed denominator the total output length is at most Dm², and
at least that quantity minus the losses from rounding and collisions.
[OD14, §11.7, Ex. 11.36] -/
private lemma length_bounds (G : List UniqueGameConstraint) {r δ : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {D : ℕ}
    (hD : 2 * (Fintype.card (BoolCube q × BoolCube q) : ℝ) ≤ D * δ) :
    ((testEdges (q := q) (frequency D r) G).length : ℝ) ∈
      Set.Icc (D * (G.length : ℝ) ^ 2 * (1 - ((1 + r) / 2) ^ q - δ))
        (D * (G.length : ℝ) ^ 2) := by
  rw [testEdges_length]
  have h := tally_bounds G D hr (fun e a (z : BoolCube q × BoolCube q) =>
    decide (query e z.1 ≠ query a z.2))
  simp only [decide_eq_true_eq] at h
  constructor
  · apply le_trans _ h.1
    have h₁ := mul_le_mul_of_nonneg_left (testMass_retained q G hr)
      (show (0 : ℝ) ≤ G.length * (D : ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hD (sq_nonneg (G.length : ℝ))
    linarith only [h₁, h₂]
  · apply le_trans h.2
    linarith only [mul_le_mul_of_nonneg_left (retained_le q G hr)
      (show (0 : ℝ) ≤ G.length * (D : ℝ) by positivity)]

/-- Rounding undercounts cut edges by at most δDm². No loss here comes
from omitting loops. [OD14, §11.7, Ex. 11.36] -/
private lemma cut_bounds (G : List UniqueGameConstraint) {r δ : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {D : ℕ}
    (hD : 2 * (Fintype.card (BoolCube q × BoolCube q) : ℝ) ≤ D * δ)
    (f : ℕ → Bool) :
    let s := idealScore G r (fun v x => f (vertex (q := q) v x))
    (((testEdges (q := q) (frequency D r) G).filter fun e => f e.1 ≠ f e.2).length : ℝ) ∈
      Set.Icc (D * (G.length : ℝ) * s - D * (G.length : ℝ) ^ 2 * δ) (D * (G.length : ℝ) * s) := by
  intro s
  rw [testEdges_cut]
  have h := tally_bounds G D hr (fun e a (z : BoolCube q × BoolCube q) =>
    decide (f (query e z.1) ≠ f (query a z.2)))
  have mass : testMass G r (fun e a (z : BoolCube q × BoolCube q) =>
      if f (query e z.1) ≠ f (query a z.2) then 1 else 0) = s :=
    testMass_cut G hr (fun v x => f (vertex (q := q) v x))
  simp only [decide_eq_true_eq, mass] at h
  constructor
  · apply le_trans _ h.1
    linarith only [mul_le_mul_of_nonneg_left hD (sq_nonneg (G.length : ℝ))]
  · apply le_trans h.2
    exact le_of_eq (by ring)

/-- Renormalizing after edge deletion changes the cut fraction by at most
the fraction of deleted edges.

**Proof sketch.** Write the fraction with the original denominator as the
new cut fraction times the retained fraction. Bound the new fraction by one. -/
private lemma normalize_counts {M L C a δ γ : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hc : C ∈ Set.Icc 0 L) (hl : L ∈ Set.Icc (M * (1 - γ)) M)
    (hs : C ∈ Set.Icc (M * (a - δ)) (M * a)) :
    C / L ∈ Set.Icc (a - δ) (a + γ) := by
  have h₀ := div_nonneg hc.1 hL.le
  have h₁ := div_le_one_of_le₀ hc.2 hL.le
  have hmul := div_mul_cancel₀ C hL.ne'
  constructor
  · apply le_of_mul_le_mul_left _ hM
    linarith only [hs.1, hmul, mul_le_mul_of_nonneg_left hl.2 h₀]
  · apply le_of_mul_le_mul_left _ hM
    linarith only [hs.2, hl.1, hmul,
      mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hl.2)]

/-- A fixed integer frequency table implements the ideal cut scores for
every nonempty game, with one-sided error δ from rounding and the largest
kernel atom as additional upper error. [OD14, §11.7, Ex. 11.36]

**Proof sketch.** Choose a denominator larger than twice the table size
divided by the tolerance. Even in dimension one, the omitted loops and
rounding cannot exhaust the edge list. Apply the count bounds and normalize. -/
lemma exists_frequency_table (q : ℕ) [NeZero q] {r δ : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hd : 0 < δ) (hsmall : δ < (1 - r) / 2) :
    ∃ k : BoolCube q × BoolCube q → ℕ, ∀ G : List UniqueGameConstraint, G ≠ [] →
      testEdges k G ≠ [] ∧ ∀ f : ℕ → Bool,
      let s := idealScore G r (fun v x => f (vertex (q := q) v x)) / G.length
      (((testEdges k G).filter fun e => f e.1 ≠ f e.2).length : ℝ) / (testEdges k G).length ∈
        Set.Icc (s - δ) (s + (((1 + r) / 2) ^ q + δ)) := by
  obtain ⟨D, h⟩ := exists_nat_gt (2 * (Fintype.card (BoolCube q × BoolCube q) : ℝ) / δ)
  have hD := ((div_lt_iff₀ hd).mp h).le
  have hp : 0 < (D : ℝ) := lt_of_le_of_lt (by positivity) h
  refine ⟨frequency D r, ?_⟩
  intro G hn
  have hm : (0 : ℝ) < G.length := by exact_mod_cast List.length_pos_of_ne_nil hn
  have hl := length_bounds G (Set.Ioo_subset_Icc_self hr) hD
  have hpow : ((1 + r) / 2) ^ q ≤ (1 + r) / 2 := by
    simpa using pow_le_pow_of_le_one (show 0 ≤ (1 + r) / 2 by linarith [hr.1])
      (by linarith [hr.2]) (NeZero.pos q)
  have hL := lt_of_lt_of_le (mul_pos (by positivity)
    (show 0 < 1 - ((1 + r) / 2) ^ q - δ by linarith)) hl.1
  refine ⟨List.length_pos_iff.mp (by exact_mod_cast hL), ?_⟩
  intro f s
  have hc := cut_bounds G (Set.Ioo_subset_Icc_self hr) hD f
  refine normalize_counts (M := D * (G.length : ℝ) ^ 2) (by positivity) hL
    ⟨by positivity, by exact_mod_cast List.length_filter_le _ _⟩
    (by rwa [← sub_sub]) ?_
  unfold s
  rw [mul_sub]
  have cancel (a : ℝ) : (D : ℝ) * (G.length : ℝ) ^ 2 * (a / G.length) = D * (G.length : ℝ) * a := by
    field_simp
  rw [cancel]
  exact hc

end BooleanAnalysis.GaussianSpace.UniqueGames
