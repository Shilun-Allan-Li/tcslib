/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.Hypercontractivity.Cube.Decomposition
import TCSlib.BooleanAnalysis.ThresholdFunctions.Basic
import Mathlib.Logic.Equiv.Fintype
set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Fourier projection and coordinate symmetry

## Main definitions

This module introduces no new definitions.

## Main results

Fourier coefficients commute with coordinate permutations and averaging.
The sum of coordinate differences acts on a Fourier character by its degree.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §5.3.
-/

open scoped BigOperators
namespace BooleanAnalysis.ThresholdFunctions
/-- Uniform expectation is invariant under a bit flip. -/
lemma expect_comp_flipBit {n : ℕ} (f : BooleanFunc n) (i : Fin n) :
    expect (fun x ↦ f (flipBit x i)) = expect f := by
  rw [expect_eq_fintypeExpect, expect_eq_fintypeExpect]
  exact Fintype.expect_equiv
    (Function.Involutive.toPerm (fun x ↦ flipBit x i) (fun x ↦ flipBit_flipBit x i))
    _ _ (fun _ ↦ rfl)
/-- A bit flip negates precisely the Fourier coefficients containing that coordinate. -/
lemma fourierCoeff_comp_flipBit {n : ℕ} (f : BooleanFunc n) (i : Fin n) (S : Finset (Fin n)) :
    fourierCoeff (fun x ↦ f (flipBit x i)) S =
      if i ∈ S then -fourierCoeff f S else fourierCoeff f S := by
  have h := expect_comp_flipBit (fun y ↦ f y * chiS S (flipBit y i)) i
  simp only [flipBit_flipBit] at h
  rw [fourierCoeff_eq_expect, h]
  simp_rw [chiS_flipBit_eq]
  split_ifs
  · simp_rw [mul_neg]
    rw [expect_neg]
    rfl
  · rfl
/-- Fourier coefficients commute with finite sums. -/
lemma fourierCoeff_sum_functions {ι : Type*} [Fintype ι] {n : ℕ}
    (f : ι → BooleanFunc n) (S : Finset (Fin n)) :
    fourierCoeff (fun x ↦ ∑ i, f i x) S = ∑ i, fourierCoeff (f i) S := by
  simp_rw [fourierCoeff_eq, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
/-- The coordinate difference projects onto sets containing the coordinate. -/
lemma fourierCoeff_flip_difference {n : ℕ} (f : BooleanFunc n) (i : Fin n) (S : Finset (Fin n)) :
    fourierCoeff (fun x ↦ (f x - f (flipBit x i)) / 2) S =
      if i ∈ S then fourierCoeff f S else 0 := by
  rw [fourierCoeff_eq_expect]
  have he (x : BoolCube n) : (f x - f (flipBit x i)) / 2 * chiS S x =
      (1 / 2 : ℝ) * (f x * chiS S x - f (flipBit x i) * chiS S x) := by ring
  simp_rw [he]
  rw [expect_const_mul, expect_sub, ← fourierCoeff_eq_expect,
    ← fourierCoeff_eq_expect, fourierCoeff_comp_flipBit]
  split_ifs <;> ring
/-- The cube Laplacian multiplies each Fourier coefficient by its degree.

**Proof sketch.** Sum the coordinate projections; exactly `S.card` survive. -/
lemma fourierCoeff_sum_flip_differences {n : ℕ} (f : BooleanFunc n) (S : Finset (Fin n)) :
    fourierCoeff (fun x ↦ ∑ i, (f x - f (flipBit x i)) / 2) S =
      (S.card : ℝ) * fourierCoeff f S := by
  rw [fourierCoeff_sum_functions]
  simp_rw [fourierCoeff_flip_difference]
  simp
/-- A Walsh character is the product of the selected coordinate signs. [OD14, §1.2] -/
lemma chiS_eq_product {n : ℕ} (S : Finset (Fin n)) (x : BoolCube n) :
    chiS S x = ∏ i ∈ S, boolToSign (x i) := rfl
/-- Characters are invariant under simultaneous reindexing of their set and input. -/
lemma chiS_image_reindex {n m : ℕ} (e : Fin n ≃ Fin m) (S : Finset (Fin n)) (x : BoolCube n) :
    chiS (S.image e) (fun j ↦ x (e.symm j)) = chiS S x := by
  classical
  rw [chiS_eq_product, chiS_eq_product, Finset.prod_image]
  · simp only [e.symm_apply_apply]
  · exact fun _ _ _ _ h ↦ e.injective h
/-- Fourier coefficients commute with coordinate reindexing.

**Proof sketch.** Reindex the uniform expectation by the induced cube equivalence. -/
lemma fourierCoeff_reindex {n m : ℕ} (e : Fin n ≃ Fin m)
    (f : BooleanFunc n) (S : Finset (Fin n)) :
    fourierCoeff (fun x : BoolCube m ↦ f (fun i ↦ x (e i))) (S.image e) = fourierCoeff f S := by
  let E : BoolCube n ≃ BoolCube m :=
    { toFun := fun x j ↦ x (e.symm j)
      invFun := fun x i ↦ x (e i)
      left_inv := fun x ↦ by funext i; simp
      right_inv := fun x ↦ by funext j; simp }
  rw [fourierCoeff_eq_expect, fourierCoeff_eq_expect,
    expect_eq_fintypeExpect, expect_eq_fintypeExpect]
  symm
  apply Fintype.expect_equiv E
  intro x
  change f x * chiS S x = f (fun i ↦ x (e.symm (e i))) *
    chiS (S.image e) (fun j ↦ x (e.symm j))
  simp only [e.symm_apply_apply, chiS_image_reindex]
/-- Fourier coefficients commute with subtraction and division by a scalar. -/
lemma fourierCoeff_sub_div {n : ℕ} (f g : BooleanFunc n) (c : ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x ↦ f x - g x / c) S =
      fourierCoeff f S - fourierCoeff g S / c := by
  simp_rw [fourierCoeff_eq, sub_mul, div_mul_eq_mul_div,
    Finset.sum_sub_distrib, ← Finset.sum_div]
  ring
/-- Averaging the final coordinate is the arithmetic mean of its two restrictions. -/
lemma avgLast_apply_eq {n : ℕ} (f : BooleanFunc (n + 1)) (x : BoolCube n) :
    Hypercontractivity.avgLast f x = (f (Fin.snoc x false) + f (Fin.snoc x true)) / 2 := rfl
/-- The final-coordinate half-difference is half the difference of the two restrictions.
[OD14, Cor. 9.6 (proof)] -/
lemma diffLast_apply_eq {n : ℕ} (f : BooleanFunc (n + 1)) (x : BoolCube n) :
    Hypercontractivity.diffLast f x = (f (Fin.snoc x false) - f (Fin.snoc x true)) / 2 := rfl
/-- The uniform weight of a cube point is the inverse of two to the dimension. [OD14, §1.1] -/
lemma uniformWeight_eq_inv_pow (n : ℕ) : uniformWeight n = (2 : ℝ)⁻¹ ^ n := rfl
/-- Averaging two final coordinates preserves coefficients supported on old coordinates.

**Proof sketch.** Apply the one-coordinate projection identity twice. -/
lemma fourierCoeff_avgLastTwo {n : ℕ} (f : BooleanFunc ((n + 1) + 1)) (S : Finset (Fin n)) :
    fourierCoeff (fun x ↦
      (f (Fin.snoc (Fin.snoc x false) false) + f (Fin.snoc (Fin.snoc x false) true) +
        f (Fin.snoc (Fin.snoc x true) false) + f (Fin.snoc (Fin.snoc x true) true)) / 4) S =
      fourierCoeff f (S.image (fun i ↦ i.castSucc.castSucc)) := by
  have he : (fun x ↦
      (f (Fin.snoc (Fin.snoc x false) false) + f (Fin.snoc (Fin.snoc x false) true) +
        f (Fin.snoc (Fin.snoc x true) false) + f (Fin.snoc (Fin.snoc x true) true)) / 4) =
      Hypercontractivity.avgLast (Hypercontractivity.avgLast f) := by
    funext x
    simp only [avgLast_apply_eq]
    ring
  rw [he, Hypercontractivity.fourierCoeff_avgLast, Hypercontractivity.fourierCoeff_avgLast,
    Finset.image_image]
  rfl
/-- Equal-sized coordinate subsets are related by a permutation.

**Proof sketch.** Extend an equivalence between the finite subtypes to the ambient type. -/
lemma exists_perm_image_finset_eq_of_card_eq {n : ℕ} (S T : Finset (Fin n))
    (hcard : S.card = T.card) :
    ∃ e : Equiv.Perm (Fin n), S.image e = T := by
  classical
  let e : S ≃ T := Fintype.equivOfCardEq (by simpa using hcard)
  refine ⟨e.extendSubtype, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact e.extendSubtype_mem x hx
  · intro hy
    refine Finset.mem_image.mpr ⟨(e.symm ⟨y, hy⟩).val, (e.symm ⟨y, hy⟩).property, ?_⟩
    rw [e.extendSubtype_apply_of_mem]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)

end BooleanAnalysis.ThresholdFunctions

