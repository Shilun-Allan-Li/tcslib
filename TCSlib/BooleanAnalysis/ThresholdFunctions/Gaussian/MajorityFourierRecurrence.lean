/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.MajorityMonotonicity
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.FourierProjection
set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# A dimension recurrence for majority Fourier coefficients

## Main definitions

`majorityOldEmbedding` embeds the original coordinates.

## Main results

The pointwise add-two averaging identity yields the multiplier
`1 - degree / (arity + 1)` for old-coordinate Fourier coefficients.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §5.3.
-/

open scoped BigOperators
namespace BooleanAnalysis.ThresholdFunctions
/-- Embed an old coordinate into the cube with two appended coordinates. -/
def majorityOldEmbedding (k : ℕ) (i : Fin (2 * k + 1)) : Fin (2 * (k + 1) + 1) :=
  Fin.cast (show (2 * k + 1 + 1) + 1 = 2 * (k + 1) + 1 by omega) i.castSucc.castSucc
/-- The old-coordinate embedding is two successor embeddings followed by an arity cast. -/
lemma majorityOldEmbedding_apply (k : ℕ) (i : Fin (2 * k + 1)) :
    majorityOldEmbedding k i =
      Fin.cast (show (2 * k + 1 + 1) + 1 = 2 * (k + 1) + 1 by omega) i.castSucc.castSucc := rfl
/-- The old-coordinate embedding is injective. -/
lemma majorityOldEmbedding_injective (k : ℕ) : Function.Injective (majorityOldEmbedding k) := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun t : Fin (2 * (k + 1) + 1) ↦ t.val) h
/-- Adding two majority coordinates multiplies an old coefficient by one minus its normalized degree.

**Proof sketch.** Project onto the old coordinates and apply the Fourier multiplier
identity for the sum of coordinate differences. [OD14, §5.3] -/
lemma majority_fourierCoeff_old_subset (k : ℕ) (S : Finset (Fin (2 * k + 1))) :
    fourierCoeff (majority (k + 1)) (S.image (majorityOldEmbedding k)) =
      (1 - (S.card : ℝ) / (2 * (k + 1 : ℝ))) * fourierCoeff (majority k) S := by
  let e : Fin ((2 * k + 1 + 1) + 1) ≃ Fin (2 * (k + 1) + 1) :=
    { toFun := Fin.cast (by omega)
      invFun := Fin.cast (by omega)
      left_inv := fun i ↦ by apply Fin.ext; rfl
      right_inv := fun i ↦ by apply Fin.ext; rfl }
  let f : BooleanFunc ((2 * k + 1 + 1) + 1) :=
    fun x ↦ majority (k + 1) (fun i ↦ x (e.symm i))
  let T : Finset (Fin ((2 * k + 1 + 1) + 1)) := S.image (fun i ↦ i.castSucc.castSucc)
  have hpoint : (fun x ↦
      (f (Fin.snoc (Fin.snoc x false) false) + f (Fin.snoc (Fin.snoc x false) true) +
        f (Fin.snoc (Fin.snoc x true) false) + f (Fin.snoc (Fin.snoc x true) true)) / 4) =
      (fun x ↦ majority k x -
        (∑ i, (majority k x - majority k (flipBit x i)) / 2) / (2 * (k + 1 : ℝ))) := by
    funext x
    exact majority_addTwo_average_eq_flip_differences k x
  have hp := fourierCoeff_avgLastTwo f S
  rw [hpoint, fourierCoeff_sub_div, fourierCoeff_sum_flip_differences] at hp
  have ht := fourierCoeff_reindex e f T
  have hfun : (fun x : BoolCube (2 * (k + 1) + 1) ↦ f (fun i ↦ x (e i))) =
      majority (k + 1) := by
    funext x
    change majority (k + 1) (fun j ↦ x (e (e.symm j))) = majority (k + 1) x
    simp only [e.apply_symm_apply]
  have hsets : T.image e = S.image (majorityOldEmbedding k) := by
    rw [Finset.image_image]
    rfl
  rw [hfun, hsets] at ht
  rw [ht, ← hp]
  ring
/-- Majority is invariant under coordinate permutations. -/
lemma majority_reindex (k : ℕ) (e : Equiv.Perm (Fin (2 * k + 1))) :
    (fun x : BoolCube (2 * k + 1) ↦ majority k (fun i ↦ x (e i))) = majority k := by
  rw [majority_eq_thresholdSign_sum]
  funext x
  change thresholdSign (∑ i, boolToSign (x (e i))) = thresholdSign (∑ i, boolToSign (x i))
  congr 1
  exact Equiv.sum_comp e (fun i ↦ boolToSign (x i))
/-- Permuting a coordinate subset preserves its majority Fourier coefficient. -/
lemma majority_fourierCoeff_image_perm (k : ℕ) (e : Equiv.Perm (Fin (2 * k + 1)))
    (S : Finset (Fin (2 * k + 1))) :
    fourierCoeff (majority k) (S.image e) = fourierCoeff (majority k) S := by
  have h := fourierCoeff_reindex e (majority k) S
  rw [majority_reindex] at h
  exact h
/-- Majority Fourier coefficients depend only on the cardinality of their subset.

**Proof sketch.** Extend a bijection of subsets to a coordinate permutation. -/
lemma majority_fourierCoeff_eq_of_card_eq (k : ℕ)
    (S T : Finset (Fin (2 * k + 1))) (hcard : S.card = T.card) :
    fourierCoeff (majority k) S = fourierCoeff (majority k) T := by
  obtain ⟨e, he⟩ := exists_perm_image_finset_eq_of_card_eq S T hcard
  rw [← he, majority_fourierCoeff_image_perm]
end BooleanAnalysis.ThresholdFunctions

