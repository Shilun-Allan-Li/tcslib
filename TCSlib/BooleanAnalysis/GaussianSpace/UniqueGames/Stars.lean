/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.UniqueGames.Decoding
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.FourierProjection

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Long-code averages over Unique Games constraints

## Main definitions

* `permutation` reads the permutation represented by a valid table.
* `starMean` averages the reindexed right tests at a left vertex.

## Main results

Noisy influence of the star mean is bounded by the incoming influence votes.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014, §7.3, Ex. 7.30(h), §11.7, Thm. 11.74.
-/

namespace BooleanAnalysis.GaussianSpace.UniqueGames

open scoped BigOperators
open ThresholdFunctions

variable {q : ℕ}

/-- A permutation table determines an equivalence on labels. [OD14, §7.3]

**Proof sketch.** The length gives the domain bound and membership in the range
gives the codomain bound. Distinct entries imply injectivity on the finite set. -/
private lemma exists_permutation {e : UniqueGameConstraint} (he : e.Valid q) :
    ∃ π : Equiv.Perm (Fin q), ∀ j, e.table[j.val]? = some (π j).val := by
  have hl : e.table.length = q := he.2.length_eq.trans List.length_range
  let ix (j : Fin q) := Fin.cast hl.symm j
  let p (j : Fin q) : Fin q :=
    ⟨e.table.get (ix j), List.mem_range.mp (he.2.mem_iff.mp (List.get_mem _ _))⟩
  have hinj : Function.Injective p := by
    intro i j hij
    have hd := List.nodup_iff_injective_get.mp (he.2.nodup_iff.mpr List.nodup_range)
    have heq : ix i = ix j := hd (congrArg Fin.val hij)
    exact Fin.ext (congrArg (@Fin.val e.table.length) heq)
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj), fun j => ?_⟩
  exact List.getElem?_eq_getElem (show j.val < e.table.length from (ix j).isLt)

/-- A constraint acts on the labels by its table when valid, with the identity
as a default for invalid inputs. [OD14, §7.3] -/
noncomputable def permutation (q : ℕ) (e : UniqueGameConstraint) : Equiv.Perm (Fin q) :=
  if he : e.Valid q then (exists_permutation he).choose else Equiv.refl _

/-- The permutation reads the table at every valid label. -/
lemma permutation_eq {e : UniqueGameConstraint} (he : e.Valid q) (j : Fin q) :
    e.table[j.val]? = some (permutation q e j).val := by
  rw [permutation, dif_pos he]
  exact (exists_permutation he).choose_spec j

/-- Invalid constraints default to the identity permutation. -/
lemma permutation_of_not_valid {e : UniqueGameConstraint} (he : ¬e.Valid q) :
    permutation q e = Equiv.refl _ := by rw [permutation, dif_neg he]

/-- Relabeling a function transports the noisy influences by the same permutation.
[OD14, §7.3, Ex. 7.30(h)]

**Proof sketch.** Reindex the Fourier sum by the induced bijection on subsets.
The permutation preserves both the degree and the coefficient. -/
lemma noisyInfluence_reindex (ρ : ℝ) (π : Equiv.Perm (Fin q)) (f : BooleanFunc q)
    (a : Fin q) :
    KKL.noisyInfluence ρ a (fun x => f (fun j => x (π j))) =
      KKL.noisyInfluence ρ (π.symm a) f := by
  rw [KKL.noisyInfluence.eq_def, KKL.noisyInfluence.eq_def,
    ← Equiv.sum_comp π.finsetCongr]
  apply Finset.sum_congr rfl
  intro S _
  have h : a ∈ S.image π ↔ π.symm a ∈ S := by
    simp [Finset.mem_image, π.apply_eq_iff_eq_symm_apply]
  simp only [Equiv.finsetCongr_apply, Finset.map_eq_image, Equiv.coe_toEmbedding,
    h, Finset.card_image_of_injective _ π.injective, fourierCoeff_reindex]

/-- Fourier coefficients commute with averaging a family of functions. -/
lemma coeff_mean {I : Type} (s : Finset I) (f : I → BooleanFunc q)
    (S : Finset (Fin q)) :
    fourierCoeff (fun x => 𝔼 i ∈ s, f i x) S = 𝔼 i ∈ s, fourierCoeff (f i) S := by
  simp only [fourierCoeff_eq_expect, expect_eq_fintypeExpect, Finset.expect_mul]
  exact Finset.expect_comm _ _ _

/-- Averaging tests cannot raise any noisy influence above its average value.
[OD14, §7.3, Ex. 7.30(h)]

**Proof sketch.** The Fourier coefficients are linear and squaring is convex.
Apply Cauchy–Schwarz to each coefficient and sum with nonnegative weights. -/
lemma noisyInfluence_mean_le {I : Type} (s : Finset I) (f : I → BooleanFunc q)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (a : Fin q) :
    KKL.noisyInfluence ρ a (fun x => 𝔼 i ∈ s, f i x) ≤
      𝔼 i ∈ s, KKL.noisyInfluence ρ a (f i) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp [KKL.noisyInfluence.eq_def, fourierCoeff_eq]
  simp only [KKL.noisyInfluence.eq_def, coeff_mean, Finset.expect_sum_comm]
  apply Finset.sum_le_sum
  intro S _
  by_cases ha : a ∈ S
  · simp only [if_pos ha, ← Finset.mul_expect]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ _)
    simpa [Finset.expect_const hs] using
      Finset.expect_mul_sq_le_sq_mul_sq s (fun i => fourierCoeff (f i) S) (fun _ => (1 : ℝ))
  · simp [ha]

/-- Average the tests at neighbors of u after transporting their inputs by
the permutation tables. An isolated vertex gets the constant balanced test.
[OD14, §7.3, Ex. 7.30(h)] -/
noncomputable def starMean (G : List UniqueGameConstraint) (H : ℕ → BooleanFunc q)
    (u : ℕ) : BooleanFunc q :=
  fun x => if (star G u).Nonempty then
    𝔼 i ∈ star G u, H (G.get i).right (fun j => x (permutation q (G.get i) j))
  else 1 / 2

/-- On a nonempty star the mean is the uniform average over constraint positions. -/
lemma starMean_eq {G : List UniqueGameConstraint} (H : ℕ → BooleanFunc q)
    {u : ℕ} (hu : (star G u).Nonempty) (x : BoolCube q) :
    starMean G H u x =
      𝔼 i ∈ star G u, H (G.get i).right (fun j => x (permutation q (G.get i) j)) := by
  rw [starMean, if_pos hu]

/-- Isolated left vertices use the constant balanced test. -/
lemma starMean_of_empty {G : List UniqueGameConstraint} (H : ℕ → BooleanFunc q)
    {u : ℕ} (hu : ¬(star G u).Nonempty) :
    starMean G H u = fun _ => 1 / 2 := by
  funext x
  rw [starMean, if_neg hu]

/-- The mean stays in the unit interval. -/
lemma starMean_mem (G : List UniqueGameConstraint) {H : ℕ → BooleanFunc q}
    (hh : ∀ v x, H v x ∈ Set.Icc (0 : ℝ) 1) (u : ℕ) (x : BoolCube q) :
    starMean G H u x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [starMean]
  split
  · next hu =>
    exact ⟨Finset.expect_nonneg (fun _ _ => (hh _ _).1),
      Finset.expect_le hu (fun _ _ => (hh _ _).2)⟩
  · norm_num

/-- Transporting a uniform cube point along a permutation preserves expectation. -/
lemma expect_relabel (π : Equiv.Perm (Fin q)) (f : BooleanFunc q) :
    expect (fun x => f (fun j => x (π j))) = expect f := by
  rw [expect_eq_fintypeExpect, expect_eq_fintypeExpect]
  exact Fintype.expect_equiv (Equiv.arrowCongr π.symm (Equiv.refl Bool)) _ _ (fun _ => rfl)

/-- The star mean is balanced when the right tests are balanced.
[OD14, §7.3, Ex. 7.30(h)] -/
lemma starMean_balanced (G : List UniqueGameConstraint) {H : ℕ → BooleanFunc q}
    (hh : ∀ v, expect (H v) = 1 / 2) (u : ℕ) :
    expect (starMean G H u) = 1 / 2 := by
  by_cases hu : (star G u).Nonempty
  · rw [expect_eq_fintypeExpect]
    simp only [starMean_eq H hu]
    rw [Finset.expect_comm]
    simp only [← expect_eq_fintypeExpect, expect_relabel, hh, Finset.expect_const hu]
  · rw [starMean_of_empty H hu, expect_const]

/-- A permutation constraint forwards precisely the vote at the inverse image
of the selected left label. [OD14, §7.3, Ex. 7.30(h)] -/
lemma vote_permutation (w : ℕ → Fin q → ℝ) {e : UniqueGameConstraint}
    (he : e.Valid q) (a : Fin q) :
    vote w e a = w e.right ((permutation q e).symm a) := by
  rw [vote_eq]
  simp only [permutation_eq he, Option.some.injEq, Fin.val_inj,
    Equiv.apply_eq_iff_eq_symm_apply]
  simp

/-- The degree times each noisy influence of a star mean is at most the sum
of the corresponding incoming influence votes. [OD14, §7.3, Ex. 7.30(h)]

**Proof sketch.** Apply convexity to the star average and use the permutation
identity term by term. For isolated vertices both sides vanish. -/
lemma starMean_votes {G : List UniqueGameConstraint} (hG : ∀ e ∈ G, e.Valid q)
    (H : ℕ → BooleanFunc q) {ρ : ℝ} (hρ : 0 ≤ ρ) (u : ℕ) (a : Fin q) :
    (star G u).card * KKL.noisyInfluence ρ a (starMean G H u) ≤
      ∑ i ∈ star G u, vote (fun v j => KKL.noisyInfluence ρ j (H v)) (G.get i) a := by
  obtain hu | hu := (star G u).eq_empty_or_nonempty
  · simp [hu]
  let f (i : Fin G.length) (x : BoolCube q) :=
    H (G.get i).right (fun j => x (permutation q (G.get i) j))
  rw [show starMean G H u = fun x => 𝔼 i ∈ star G u, f i x from funext (starMean_eq H hu)]
  refine (mul_le_mul_of_nonneg_left (noisyInfluence_mean_le _ f hρ a) (by positivity)).trans ?_
  rw [← nsmul_eq_mul, Finset.card_smul_expect]
  apply le_of_eq
  exact Finset.sum_congr rfl fun i _ => by
    rw [vote_permutation _ (hG _ (List.get_mem _ _))]
    exact noisyInfluence_reindex _ _ _ _

end BooleanAnalysis.GaussianSpace.UniqueGames
