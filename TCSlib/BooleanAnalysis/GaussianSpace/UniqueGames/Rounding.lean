/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.UniqueGames.Queries

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Rounding the finite test to integer multiplicities

## Main definitions

* `frequency` rounds down the fixed joint law at a common denominator.
* `copies` compensates for the left degree using integer division.

## Main results

The resulting edge counts underestimate any indicator statistic by at most
twice the number of query pairs times the square of the input length in rows.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014, §7.3, Ex. 7.30(h), §11.7, Thm. 11.74 and Ex. 11.36.
-/

namespace BooleanAnalysis.GaussianSpace.UniqueGames

open scoped BigOperators
open ThresholdFunctions Hypercontractivity

variable {q : ℕ}

/-- Integer multiplicity table for a fixed alphabet and a fixed noise law.
[OD14, §11.7, Ex. 11.36] -/
noncomputable def frequency (D : ℕ) (r : ℝ) (z : BoolCube q × BoolCube q) : ℕ :=
  ⌊D * queryWeight r z⌋₊

/-- The multiplicity table rounds the scaled joint distribution down. -/
lemma frequency_eq (D : ℕ) (r : ℝ) (z : BoolCube q × BoolCube q) :
    frequency D r z = ⌊D * queryWeight r z⌋₊ := rfl

/-- Number of copies of one edge for a game with m constraints, left degree
d and frequency k. [OD14, §11.7, Ex. 11.36] -/
def copies (m d k : ℕ) : ℕ := k * m / d

/-- Copy counts use integer division, including on malformed inputs. -/
lemma copies_eq (m d k : ℕ) : copies m d k = k * m / d := rfl

/-- Each copy count after multiplying by the degree lies within 2m below
the scaled probability. [OD14, §11.7, Ex. 11.36]

**Proof sketch.** The first floor costs at most m and the remainder of the
second division is below the degree, which is at most m. -/
private lemma copies_bounds {m d : ℕ} (hd : 0 < d) (hm : d ≤ m) (D : ℕ)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : BoolCube q × BoolCube q) :
    d * (copies m d (frequency D r z) : ℝ) ∈
      Set.Icc (m * (D * queryWeight r z - 2)) (m * (D * queryWeight r z)) := by
  let k := frequency D r z
  have hlo : (D : ℝ) * queryWeight r z < k + 1 := Nat.lt_floor_add_one _
  have hhi : (k : ℝ) ≤ D * queryWeight r z :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (queryWeight_nonneg hr z))
  have h₁ : ((k * m / d : ℕ) : ℝ) * d ≤ (k : ℝ) * m := by
    exact_mod_cast Nat.div_mul_le_self (k * m) d
  have h₂ : (k : ℝ) * m < (((k * m / d : ℕ) : ℝ) + 1) * d := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (k * m / d))
  rw [copies_eq]
  change (d : ℝ) * ((k * m / d : ℕ) : ℝ) ∈ _
  constructor
  · linarith [mul_le_mul_of_nonneg_left hlo.le (Nat.cast_nonneg (α := ℝ) m),
      show (d : ℝ) ≤ m by exact_mod_cast hm]
  · linarith [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) m)]

/-- Sum the two rounding errors over the fixed finite table, retaining only
the pairs satisfying a predicate. -/
private lemma table_bounds {m d : ℕ} (hd : 0 < d) (hm : d ≤ m) (D : ℕ)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (p : BoolCube q × BoolCube q → Bool) :
    let mass := ∑ z, queryWeight r z * (if p z then 1 else 0)
    d * (∑ z, if p z then (copies m d (frequency D r z) : ℝ) else 0) ∈
      Set.Icc (m * (D * mass - 2 * Fintype.card (BoolCube q × BoolCube q))) (m * (D * mass)) := by
  dsimp only
  have item (z : BoolCube q × BoolCube q) :
      (d : ℝ) * (if p z then (copies m d (frequency D r z) : ℝ) else 0) ∈
        Set.Icc (m * (D * (queryWeight r z * (if p z then 1 else 0)) - 2))
          (m * (D * (queryWeight r z * (if p z then 1 else 0)))) := by
    cases h : p z
    · simp
    · simpa using copies_bounds hd hm D hr z
  have lower := Finset.sum_le_sum (s := Finset.univ) fun z _ => (item z).1
  have upper := Finset.sum_le_sum (s := Finset.univ) fun z _ => (item z).2
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at lower upper
  exact ⟨by linarith, upper⟩

/-- A rounded block counts all accepted queries for a given constraint pair.
[OD14, §11.7, Ex. 11.36] -/
noncomputable def blockCount (m d : ℕ) (k : BoolCube q × BoolCube q → ℕ)
    (p : UniqueGameConstraint → UniqueGameConstraint → BoolCube q × BoolCube q → Bool)
    (e a : UniqueGameConstraint) : ℝ :=
  ∑ z, if p e a z then (copies m d (k z) : ℝ) else 0

/-- Only query pairs passing the predicate contribute copies. -/
lemma blockCount_eq (m d : ℕ) (k : BoolCube q × BoolCube q → ℕ)
    (p : UniqueGameConstraint → UniqueGameConstraint → BoolCube q × BoolCube q → Bool)
    (e a : UniqueGameConstraint) :
    blockCount m d k p e a = ∑ z, if p e a z then (copies m d (k z) : ℝ) else 0 := rfl

/-- A fixed first constraint contributes its scaled star average up to the
same table error, independently of degree. [OD14, §11.7, Ex. 11.36]

**Proof sketch.** Average the degree-scaled count bounds over the partner
constraints. The degree times this average equals the unscaled sum. -/
private lemma row_bounds (G : List UniqueGameConstraint) (i : Fin G.length)
    (D : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (p : UniqueGameConstraint → UniqueGameConstraint → BoolCube q × BoolCube q → Bool) :
    let s := star G (G.get i).left
    let mass := 𝔼 j ∈ s, pairMass r (fun e a z => if p e a z then 1 else 0) (G.get i) (G.get j)
    (∑ j ∈ s, blockCount G.length s.card (frequency D r) p (G.get i) (G.get j)) ∈
      Set.Icc (G.length * (D * mass - 2 * Fintype.card (BoolCube q × BoolCube q)))
        (G.length * (D * mass)) := by
  intro s mass
  have hs : s.Nonempty := star_nonempty G i
  have hd : s.card ≤ G.length := by simpa using Finset.card_le_univ s
  have h (j : Fin G.length) := table_bounds (Finset.card_pos.mpr hs) hd D hr (p (G.get i) (G.get j))
  have lower := Finset.expect_le_expect (s := s) fun j _ => (h j).1
  have upper := Finset.expect_le_expect (s := s) fun j _ => (h j).2
  have cancel (f : Fin G.length → ℝ) :
      (s.card : ℝ) * (𝔼 j ∈ s, f j) = ∑ j ∈ s, f j := by
    rw [← nsmul_eq_mul, Finset.card_smul_expect]
  simp only [← Finset.mul_expect, Finset.expect_sub_distrib, Finset.expect_const hs,
    cancel] at lower upper
  exact ⟨lower, upper⟩

/-- Total multiplicity of queries passing a given test, before normalization.
[OD14, §11.7, Ex. 11.36] -/
noncomputable def tally (G : List UniqueGameConstraint) (k : BoolCube q × BoolCube q → ℕ)
    (p : UniqueGameConstraint → UniqueGameConstraint → BoolCube q × BoolCube q → Bool) : ℝ :=
  ∑ i : Fin G.length, ∑ j ∈ star G (G.get i).left,
    blockCount G.length (star G (G.get i).left).card k p (G.get i) (G.get j)

/-- A tally sums the block counts over ordered pairs from a common star. -/
lemma tally_eq (G : List UniqueGameConstraint) (k : BoolCube q × BoolCube q → ℕ)
    (p : UniqueGameConstraint → UniqueGameConstraint → BoolCube q × BoolCube q → Bool) :
    tally G k p = ∑ i : Fin G.length, ∑ j ∈ star G (G.get i).left,
      blockCount G.length (star G (G.get i).left).card k p (G.get i) (G.get j) := rfl

/-- At denominator D the error in a tally is at most twice the table size
times the squared constraint count. [OD14, §11.7, Ex. 11.36]

**Proof sketch.** Sum the degree-independent bound for each first constraint. -/
lemma tally_bounds (G : List UniqueGameConstraint) (D : ℕ) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (p : UniqueGameConstraint → UniqueGameConstraint → BoolCube q × BoolCube q → Bool) :
    let mass := testMass G r (fun e a z => if p e a z then 1 else 0)
    tally G (frequency D r) p ∈
      Set.Icc (G.length * (D * mass - G.length * (2 * Fintype.card (BoolCube q × BoolCube q))))
        (G.length * (D * mass)) := by
  rw [tally_eq]
  have h (i : Fin G.length) := row_bounds G i D hr p
  have lower := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).1
  have upper := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).2
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at lower upper
  rw [mul_left_comm (2 : ℝ) (G.length : ℝ)] at lower
  exact ⟨lower, upper⟩

end BooleanAnalysis.GaussianSpace.UniqueGames
