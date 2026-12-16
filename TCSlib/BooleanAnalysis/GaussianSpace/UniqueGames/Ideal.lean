/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.UniqueGames.Stars
import TCSlib.BooleanAnalysis.ThresholdFunctions.Affine
import TCSlib.BooleanAnalysis.ThresholdFunctions.BitFlipSets

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# The ideal two-query Max-Cut test

## Main definitions

* `idealScore` sums disagreement probabilities over left stars, with each
  star weighted by its number of constraints.
* `balancedTest` extracts a balanced test from an arbitrary cut.

## Main results

An upper bound by balanced agreement and a lower bound from dictator codes.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014, §7.3, Ex. 7.30(h), §11.7, Thm. 11.74 and Ex. 11.36.
-/

namespace BooleanAnalysis.GaussianSpace.UniqueGames

open scoped BigOperators
open ThresholdFunctions

variable {q : ℕ}

/-- Sum of the ideal disagreement probabilities at correlation −r, measured
in units of the constraint count. A cut assigns a bit to each right vertex
and cube point. [OD14, §11.7, Thm. 11.74] -/
noncomputable def idealScore (G : List UniqueGameConstraint) (r : ℝ)
    (cut : ℕ → BoolCube q → Bool) : ℝ :=
  ∑ i : Fin G.length, (1 - noiseStability (-r)
    (starMean G (fun v x => boolToSign (cut v x)) (G.get i).left)) / 2

/-- The ideal score counts each left endpoint with its multiplicity. -/
lemma idealScore_eq (G : List UniqueGameConstraint) (r : ℝ)
    (cut : ℕ → BoolCube q → Bool) :
    idealScore G r cut = ∑ i : Fin G.length, (1 - noiseStability (-r)
      (starMean G (fun v x => boolToSign (cut v x)) (G.get i).left)) / 2 := rfl

/-- Take the difference of antipodal values and rescale from [−2,2] to [0,1].
[OD14, §11.7, Thm. 11.74] -/
noncomputable def balancedTest (f : BooleanFunc q) : BooleanFunc q :=
  fun x => 1 / 4 * (f x - f (flipSet x Finset.univ)) + 1 / 2

/-- The balanced test is one half plus a quarter of the antipodal difference. -/
lemma balancedTest_eq (f : BooleanFunc q) (x : BoolCube q) :
    balancedTest f x = 1 / 4 * (f x - f (flipSet x Finset.univ)) + 1 / 2 := rfl

/-- A cut yields a test with values in the unit interval. -/
lemma balancedTest_mem (c : BoolCube q → Bool) (x : BoolCube q) :
    balancedTest (fun y => boolToSign (c y)) x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [balancedTest_eq]
  cases c x <;> cases c (flipSet x Finset.univ) <;>
    norm_num [boolToSign_true, boolToSign_false]

/-- The two terms of the antipodal difference have equal expectation. -/
private lemma mean_difference (f : BooleanFunc q) :
    expect (fun x => f x - f (flipSet x Finset.univ)) = 0 := by
  rw [expect_sub, ← fourierCoeff_empty, ← fourierCoeff_empty,
    fourierCoeff_comp_flipSet]
  simp

/-- The balanced test has mean one half for every input function. -/
lemma balancedTest_expect (f : BooleanFunc q) : expect (balancedTest f) = 1 / 2 := by
  unfold balancedTest
  rw [expect_add, expect_const_mul, mean_difference, expect_const]
  ring

/-- Agreement of the balanced test controls disagreement of the original
test. [OD14, §11.7, Thm. 11.74]

**Proof sketch.** The antipodal difference doubles odd Fourier coefficients
and kills even coefficients. In negative-correlation disagreement the odd
levels contribute positively and the even levels contribute nonpositively.
An affine change translates this comparison to agreement probabilities. -/
private lemma disagreement_le {r : ℝ} (hr : 0 ≤ r) (f : BooleanFunc q) :
    (1 - noiseStability (-r) f) / 2 ≤ 2 * noiseStability r (balancedTest f) := by
  let d : BooleanFunc q := fun x => f x - f (flipSet x Finset.univ)
  have h : -4 * noiseStability (-r) f ≤ noiseStability r d := by
    rw [noiseStability_eq, noiseStability_eq, stability_formula, stability_formula, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S _
    have hd : fourierCoeff d S = fourierCoeff f S - (-1 : ℝ) ^ S.card * fourierCoeff f S := by
      rw [show fourierCoeff d S = fourierCoeff f S -
          fourierCoeff (fun x => f (flipSet x Finset.univ)) S by
            simp only [d, fourierCoeff_eq_expect, sub_mul, expect_sub],
        fourierCoeff_comp_flipSet, Finset.inter_univ]
    rw [hd]
    rcases Nat.even_or_odd S.card with he | ho
    · rw [he.neg_pow, he.neg_pow, one_pow, one_mul, sub_self]
      simpa using mul_nonpos_of_nonpos_of_nonneg (show (-4 : ℝ) ≤ 0 by norm_num)
        (mul_nonneg (pow_nonneg hr S.card) (sq_nonneg (fourierCoeff f S)))
    · rw [ho.neg_pow, ho.neg_pow, one_pow]
      exact le_of_eq (by ring)
  unfold balancedTest
  rw [noiseStability_affine, mean_difference]
  dsimp only [d] at h
  linarith

/-- Balancing commutes with averaging on a nonempty star. -/
private lemma balance_star {G : List UniqueGameConstraint} {u : ℕ}
    (hu : (star G u).Nonempty) (H : ℕ → BooleanFunc q) :
    balancedTest (starMean G H u) = starMean G (fun v => balancedTest (H v)) u := by
  funext x
  simp only [balancedTest_eq, starMean_eq _ hu, flipSet_univ,
    Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    Finset.expect_const hu]

/-- The ideal score of any cut is bounded by the total balanced agreement.
[OD14, §11.7, Thm. 11.74] -/
lemma idealScore_le (G : List UniqueGameConstraint) {r : ℝ} (hr : 0 ≤ r)
    (cut : ℕ → BoolCube q → Bool) :
    idealScore G r cut ≤ ∑ i : Fin G.length, 2 * noiseStability r
      (starMean G (fun v => balancedTest (fun x => boolToSign (cut v x))) (G.get i).left) := by
  rw [idealScore_eq]
  apply Finset.sum_le_sum
  intro i _
  have hu : (star G (G.get i).left).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  exact (disagreement_le hr _).trans_eq (by rw [balance_star hu])

/-- Summing star averages with the original multiplicities gives the original
sum. Partition the positions by the left endpoint and cancel each degree. -/
lemma sum_star_mean (G : List UniqueGameConstraint) (f : Fin G.length → ℝ) :
    (∑ i : Fin G.length, 𝔼 j ∈ star G (G.get i).left, f j) = ∑ i, f i := by
  let v (i : Fin G.length) := (G.get i).left
  have hv : ∀ i ∈ Finset.univ, v i ∈ Finset.univ.image v :=
    fun _ hi => Finset.mem_image_of_mem _ hi
  rw [← Finset.sum_fiberwise_of_maps_to hv, ← Finset.sum_fiberwise_of_maps_to hv f]
  apply Finset.sum_congr rfl
  intro u _
  calc
    _ = ∑ _ ∈ star G u, 𝔼 j ∈ star G u, f j :=
      Finset.sum_congr rfl fun i hi => by rw [show (G.get i).left = u from
        (Finset.mem_filter.mp hi).2]
    _ = _ := by rw [Finset.sum_const, Finset.card_smul_expect]; rfl

/-- The Walsh coefficients of a mixture of dictators count their frequencies.
[OD14, §2.1] -/
private lemma dictator_coeff {I : Type} (s : Finset I) (a : I → Fin q)
    (S : Finset (Fin q)) :
    fourierCoeff (fun x => 𝔼 i ∈ s, boolToSign (x (a i))) S =
      𝔼 i ∈ s, if {a i} = S then (1 : ℝ) else 0 := by
  change fourierCoeff (fun x => 𝔼 i ∈ s, dictator (a i) x) S = _
  rw [coeff_mean s (fun i => dictator (a i))]
  apply Finset.expect_congr rfl
  intro i _
  rw [dictator_eq_chi]
  exact fourier_coeff_chi _ _

/-- A mixture of dictators loses at most its fraction of incorrect coordinates
relative to the ideal dictator acceptance. [OD14, §11.7, Thm. 11.74]

**Proof sketch.** The Fourier spectrum lies on level one. Retain the squared
coefficient p² of the desired coordinate, then use 1 − p² ≤ 2(1 − p). -/
private lemma dictator_score {I : Type} (s : Finset I) (hs : s.Nonempty)
    (a : I → Fin q) (j : Fin q) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (1 + r) / 2 - (1 - 𝔼 i ∈ s, if a i = j then (1 : ℝ) else 0) ≤
      (1 - noiseStability (-r) (fun x => 𝔼 i ∈ s, boolToSign (x (a i)))) / 2 := by
  let f : BooleanFunc q := fun x => 𝔼 i ∈ s, boolToSign (x (a i))
  have hlevel (S : Finset (Fin q)) :
      0 ≤ -((-r) ^ S.card * fourierCoeff f S ^ 2) := by
    by_cases h : S.card = 1
    · rw [h, pow_one, neg_mul, neg_neg]
      exact mul_nonneg hr.1 (sq_nonneg _)
    · have hz (i : I) : ({a i} : Finset (Fin q)) ≠ S := by
        rintro rfl
        simp at h
      simp [f, dictator_coeff, hz]
  have h := Finset.single_le_sum (f := fun S => -((-r) ^ S.card * fourierCoeff f S ^ 2))
    (fun S _ => hlevel S) (Finset.mem_univ {j})
  dsimp only at h
  rw [Finset.sum_neg_distrib, ← stability_formula, Finset.card_singleton, pow_one,
    neg_mul, neg_neg] at h
  have hp : fourierCoeff f {j} = 𝔼 i ∈ s, if a i = j then (1 : ℝ) else 0 := by
    simp [f, dictator_coeff]
  have hp₁ : fourierCoeff f {j} ≤ 1 := by
    rw [hp]
    exact Finset.expect_le hs fun _ _ => by split <;> norm_num
  rw [← hp, noiseStability_eq]
  change _ ≤ (1 - innerProduct f (noiseOp (-r) f)) / 2
  nlinarith [mul_nonneg hr.1 (sq_nonneg (1 - fourierCoeff f {j})),
    mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hp₁)]

/-- The dictator cut loses at most the number of violated constraints in
unnormalized score. [OD14, §11.7, Thm. 11.74]

**Proof sketch.** At each star the coordinate selected by the left label has
frequency equal to the local satisfaction probability. Sum the dictator score
bound over positions and undo the star averages. -/
lemma dictator_score_sum {G : List UniqueGameConstraint} (hG : ∀ e ∈ G, e.Valid q)
    (label : ℕ → Fin q) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.length * ((1 + r) / 2 - (1 - uniqueGameAssignmentValue G label)) ≤
      idealScore G r (fun v x => x (label v)) := by
  by_cases hn : G = []
  · subst G; simp [idealScore_eq]
  let ok (e : UniqueGameConstraint) :=
    decide (e.table[(label e.right).val]? = some (label e.left).val)
  let hit (i : Fin G.length) : ℝ := if ok (G.get i) then 1 else 0
  have local_score (i : Fin G.length) :
      (1 + r) / 2 - (1 - 𝔼 j ∈ star G (G.get i).left, hit j) ≤
      (1 - noiseStability (-r)
        (starMean G (fun v x => boolToSign (x (label v))) (G.get i).left)) / 2 := by
    let u := (G.get i).left
    let a (j : Fin G.length) := permutation q (G.get j) (label (G.get j).right)
    have hu : (star G u).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hhit : (𝔼 j ∈ star G u, hit j) =
        𝔼 j ∈ star G u, if a j = label u then (1 : ℝ) else 0 := by
      apply Finset.expect_congr rfl
      intro j hj
      have he : (G.get j).left = u := (Finset.mem_filter.mp hj).2
      simp only [hit, ok, permutation_eq (hG _ (List.get_mem _ j)), he, Option.some.injEq,
        Fin.val_inj, decide_eq_true_eq, a]
    rw [hhit, show starMean G (fun v x => boolToSign (x (label v))) u =
      fun x => 𝔼 j ∈ star G u, boolToSign (x (a j)) from
        funext (starMean_eq _ hu)]
    exact dictator_score _ hu a (label u) hr
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => local_score i)
  simp only [Finset.sum_sub_distrib, sum_star_mean, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [idealScore_eq, uniqueGameAssignmentValue.eq_def, ← sum_flags G ok]
  have hl : (G.length : ℝ) ≠ 0 := by simp [hn]
  convert h using 1
  change _ = _ - (_ - ∑ i, hit i)
  dsimp only [hit]
  field_simp

/-- A YES instance admits a dictator cut within twice the game tolerance of
the ideal completeness. [OD14, §11.7, Thm. 11.74]

**Proof sketch.** Approximate the supremum from below by an assignment within
one extra tolerance, then use the dictator estimate. -/
lemma exists_ideal_cut [NeZero q] {G : List UniqueGameConstraint} (hG : ∀ e ∈ G, e.Valid q)
    {r ε : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε)
    (hy : 1 - ε ≤ uniqueGameOptimum q G) :
    ∃ cut : ℕ → BoolCube q → Bool, G.length * ((1 + r) / 2 - 2 * ε) ≤ idealScore G r cut := by
  rw [uniqueGameOptimum.eq_def] at hy
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_lt_of_lt_csSup
    (Set.range_nonempty (uniqueGameAssignmentValue (q := q) G))
    ((show 1 - 2 * ε < 1 - ε by linarith).trans_le hy)
  exact ⟨_, (mul_le_mul_of_nonneg_left (by linarith : (1 + r) / 2 - 2 * ε ≤
    (1 + r) / 2 - (1 - uniqueGameAssignmentValue G a)) (by positivity)).trans
      (dictator_score_sum hG a hr)⟩

end BooleanAnalysis.GaussianSpace.UniqueGames
