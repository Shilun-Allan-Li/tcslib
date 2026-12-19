/-
Copyright (c) 2026 pjscruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pjscruggs
-/

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import TCSlib.CommunicationComplexity.DeterministicCC.Helper

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Sparse errors in low-rank representations of inner product

How many entries must be corrected if a sum of `r` separable functions is used to
represent the Boolean inner-product matrix? The sign encoding is a Walsh matrix.
On each tile of side `d`, at least `d - (r + 1)` entries must be corrected.
The extra dimension pays for the constant in the conversion from bits to signs.

## Main definitions

* `walshSign` is the sign of the parity of the coordinatewise products.

## Main results

* `card_le_rank_add_one_add_edits` gives the per-tile bound.
* `innerProduct_edits` sums the bound over a grid. The factors may vary between tiles.

## References

* [Mid05] Gatis Midrijānis, *Three lines proof of the lower bound for the matrix rigidity*,
  §2, Theorem 1, https://arxiv.org/abs/cs/0506081v2.

The source uses sign matrices and tiles of side twice a power-of-two target rank.
Here the matrix entries are bits, and we allow any dyadic tile size in the stated interval.
-/

namespace CommunicationComplexity.Deterministic.InnerProductRigidity

open Finset Matrix

noncomputable section

variable {K : Type} [Fintype K] [DecidableEq K] {r : ℕ}

/-- If the sign conversion of a square matrix has full rank and its entries agree with a
sum of `r` products off `D`, its order is at most `r + 1 + D.card`. This is the rank
deficit step in [Mid05, §2, Theorem 1] with the extra constant in the sign conversion.

**Proof sketch.** Factor the sign matrix through one coordinate per dense term, one for
the all-ones matrix, and one per error cell. Only the cell being corrected contributes
to the sparse sum at a given entry. Apply the rank bound for a matrix product. -/
private theorem block (f : K → K → ℝ) (a b : Fin r → K → ℝ)
    (D : Finset (K × K))
    (off : ∀ i j, (i, j) ∉ D → f i j = ∑ h, a h i * b h j)
    (full : (Matrix.of fun i j => 1 - 2 * f i j).rank = Fintype.card K) :
    Fintype.card K ≤ r + 1 + D.card := by
  let T := Fin r ⊕ Unit ⊕ ↥D
  let L : Matrix K T ℝ := Matrix.of fun i t => match t with
    | .inl h => -2 * a h i
    | .inr (.inl _) => 1
    | .inr (.inr z) => if z.val.1 = i then 1 else 0
  let R : Matrix T K ℝ := Matrix.of fun t j => match t with
    | .inl h => b h j
    | .inr (.inl _) => 1
    | .inr (.inr z) => if z.val.2 = j then
        -2 * (f z.val.1 j - ∑ h, a h z.val.1 * b h j) else 0
  have eq : L * R = Matrix.of fun i j => 1 - 2 * f i j := by
    ext i j
    let g (z : K × K) := (if z.1 = i then (1 : ℝ) else 0) *
      (if z.2 = j then -2 * (f z.1 j - ∑ h, a h z.1 * b h j) else 0)
    have fix : (∑ z : ↥D, g z.val) = -2 * (f i j - ∑ h, a h i * b h j) := by
      change (∑ z ∈ D.attach, g z.val) = _
      rw [Finset.sum_attach D g, sum_eq_single (i, j)]
      · simp [g]
      · rintro ⟨x, y⟩ _ ne
        by_cases h : x = i
        · have hy : y ≠ j := fun e => ne (Prod.ext h e)
          simp [g, hy]
        · simp [g, h]
      · intro h
        simp [g, off i j h]
    rw [Matrix.mul_apply]
    change (∑ t : Fin r ⊕ Unit ⊕ ↥D, L i t * R t j) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    change (∑ h, -2 * a h i * b h j) + ((∑ _ : Unit, (1 : ℝ) * 1) + ∑ z : ↥D, g z.val) =
      1 - 2 * f i j
    rw [fix]
    simp only [mul_assoc, ← mul_sum, Fintype.sum_unique]
    ring
  rw [← eq] at full
  have bd := (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
  rw [full] at bd
  simpa [T, Nat.add_assoc] using bd

/-- The sign of the binary inner product, using the Sylvester matrix convention
[Mid05, §1.3] with indices written as Boolean vectors. -/
def walshSign {t : ℕ} (x y : BoolInput t) : ℝ :=
  boolSign (∑ i, (x i && y i))

/-- The inner product of two sign rows is the order if the indices agree and zero
otherwise [Mid05, §1.3].

**Proof sketch.** Factor the sum over vectors into one sum per coordinate. Distinct
indices give a zero factor at any coordinate where they differ. -/
private theorem orth {t : ℕ} (x y : BoolInput t) :
    (∑ z : BoolInput t, walshSign x z * walshSign y z) = if x = y then (2 : ℝ)^t else 0 := by
  simp only [walshSign, boolSign_sum, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin t => Bool)
    (fun i z => boolSign (x i && z) * boolSign (y i && z))]
  split
  · next h =>
      subst y
      have sq (b : Bool) : (∑ z : Bool, boolSign (b && z) * boolSign (b && z)) = 2 := by
        cases b <;> norm_num [Fintype.sum_bool, boolSign]
      simp only [sq, prod_const, card_univ, Fintype.card_fin]
  · next h =>
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      apply prod_eq_zero (mem_univ i)
      revert hi
      cases x i <;> cases y i <;> norm_num [Fintype.sum_bool, boolSign]

/-- A Boolean Walsh tile, possibly complemented, represented by `r` products off
`D` has at most `r + 1 + D.card` rows. This adapts [Mid05, §2, Theorem 1] to bits.

**Proof sketch.** Orthogonality gives an explicit inverse to the sign matrix.
The per-cell rank bound then applies. -/
theorem card_le_rank_add_one_add_edits {t : ℕ} (c : ℝ) (hc : c * c = 1)
    (a b : Fin r → BoolInput t → ℝ)
    (D : Finset (BoolInput t × BoolInput t))
    (off : ∀ i j, (i, j) ∉ D → (1 - c * walshSign i j) / 2 = ∑ h, a h i * b h j) :
    2 ^ t ≤ r + 1 + D.card := by
  let A := Matrix.of fun i j : BoolInput t => 1 - 2 * ((1 - c * walshSign i j) / 2)
  let B := Matrix.of fun i j : BoolInput t => c * walshSign j i / (2 : ℝ)^t
  have eq : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have term (z : BoolInput t) : A i z * B z j = (walshSign i z * walshSign j z) / 2 ^ t := by
      simp only [A, B, of_apply]
      rw [show 1 - 2 * ((1 - c * walshSign i z) / 2) = c * walshSign i z by ring]
      rw [← mul_div_assoc, mul_mul_mul_comm, hc, one_mul]
    simp only [term, div_eq_mul_inv, ← Finset.sum_mul, orth]
    split <;> simp
  have full : A.rank = Fintype.card (BoolInput t) := by
    apply le_antisymm (rank_le_card_width _)
    have le := rank_mul_le_left A B
    rwa [eq, rank_one] at le
  simpa [BoolInput, Fintype.card_fun] using block _ a b D off full

/-- Let the inputs have a high part of `m` bits and a low part of `t` bits.
On fixing both high parts, suppose the inner-product bit agrees with `r` real
separable terms except on the specified low pairs. If the tile size `2 ^ t` lies
between `3(r+1)/2` and `3(r+1)`, then at least `2 N² / (9(r+1))` cells are
exceptional in total, where `N = 2^(m+t)`. This variant of [Mid05, §2, Theorem 1]
allows the factors to be chosen independently in each tile.

**Proof sketch.** The fixed high parts contribute a constant sign. Apply the
single-tile bound, then use `(2d - 3(r+1))(3(r+1) - d) ≥ 0` for the tile size
`d`. Sum over the high pairs. -/
theorem innerProduct_edits {m t : ℕ}
    (a b : BoolInput m × BoolInput m → Fin r → BoolInput t → ℝ)
    (D : BoolInput m × BoolInput m → Finset (BoolInput t × BoolInput t))
    (off : ∀ q i j, (i, j) ∉ D q →
      (if Bool.xor (∑ h, (q.1 h && q.2 h)) (∑ h, (i h && j h)) then (1 : ℝ) else 0) =
        ∑ h, a q h i * b q h j)
    (lo : 3 * (r + 1) ≤ 2 * 2 ^ t) (hi : 2 ^ t ≤ 3 * (r + 1)) :
    2 * (2 ^ (m + t)) ^ 2 ≤ 9 * (r + 1) * ∑ q, (D q).card := by
  have each (q : BoolInput m × BoolInput m) :
      2 * (2 ^ t) ^ 2 ≤ 9 * (r + 1) * (D q).card := by
    have hc : walshSign q.1 q.2 * walshSign q.1 q.2 = 1 := by
      unfold walshSign
      cases (∑ h, (q.1 h && q.2 h)) <;> norm_num [boolSign]
    have h := card_le_rank_add_one_add_edits _ hc (a q) (b q) (D q) (by
      intro i j hij
      rw [← off q i j hij, walshSign, walshSign, ← boolSign_xor]
      cases Bool.xor (∑ h, (q.1 h && q.2 h)) (∑ h, (i h && j h)) <;> norm_num [boolSign])
    nlinarith only [lo, hi, Nat.mul_le_mul_left (9 * (r + 1)) h]
  have s := sum_le_sum (s := (univ : Finset (BoolInput m × BoolInput m))) (fun i _ => each i)
  rw [sum_const, card_univ, Fintype.card_prod, smul_eq_mul, ← mul_sum] at s
  have card : Fintype.card (BoolInput m) = 2^m := by simp [BoolInput]
  rw [card] at s
  exact le_trans (le_of_eq (by ring)) s

end

end CommunicationComplexity.Deterministic.InnerProductRigidity
