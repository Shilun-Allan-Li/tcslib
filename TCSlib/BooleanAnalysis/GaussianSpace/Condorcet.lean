/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.MajorityIsStablest
import TCSlib.BooleanAnalysis.ArrowTheorem
import TCSlib.BooleanAnalysis.ThresholdFunctions.BitFlipSets
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Condorcet rationality with small influences

## Main definitions

The voting profile and the three pairwise vote vectors are reused from
`ArrowTheorem`. A rational outcome means the three social comparisons do not
form a cycle; no second voting model or probability convention is introduced.

## Main results

The final main-text application in §11.7: majority asymptotically maximizes
rationality among small-influence voting rules.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.7, pp. 369–370, final Condorcet application;
  §2.5, Theorem 2.56.
-/

open MeasureTheory Filter
open scoped BigOperators Topology

namespace BooleanAnalysis.GaussianSpace

open ThresholdFunctions ArrowTheorem

variable {n : ℕ}

/-- Relabel a strict preference order by cycling the candidates. -/
private noncomputable def rotateOrder : Fin 6 ≃ Fin 6 :=
  Equiv.ofBijective (![4, 5, 1, 0, 3, 2]) (by decide)

/-- Cycling candidates sends the first comparison to the second. -/
private lemma rotate_ab (a : Fin 6) : abPref (rotateOrder a) = bcPref a := by
  rw [abPref_eq, bcPref_eq]
  fin_cases a <;> rfl

/-- Cycling candidates sends the second comparison to the third. -/
private lemma rotate_bc (a : Fin 6) : bcPref (rotateOrder a) = caPref a := by
  rw [bcPref_eq, caPref_eq]
  fin_cases a <;> rfl

/-- Cycling candidates sends the third comparison to the first. -/
private lemma rotate_ca (a : Fin 6) : caPref (rotateOrder a) = abPref a := by
  rw [caPref_eq, abPref_eq]
  fin_cases a <;> rfl

/-- Uniform sums over profiles are invariant under cycling candidates. -/
private lemma profile_sum_rotate {n : ℕ} (F : Profile n → ℝ) :
    ∑ p : Profile n, F (fun i => rotateOrder (p i)) = ∑ p : Profile n, F p := by
  exact (Equiv.piCongrRight fun _ => rotateOrder).sum_comp F

/-- The sum of the three pairwise social correlations is three times the
negative one-third stability. [OD14, §2.5, Kalai's formula]

**Proof sketch.** Cycle the candidate names in each preference order. This
preserves the uniform profile sum and identifies the three pairwise averages. -/
private lemma expected_product_cycle {n : ℕ} (f : BooleanFunc n) :
    (1/6 : ℝ)^n * ∑ p : Profile n, (f (abVotes p) * f (bcVotes p) +
      f (bcVotes p) * f (caVotes p) + f (caVotes p) * f (abVotes p)) =
      3 * corrFunc f := by
  have hab (p : Profile n) : abVotes (fun i => rotateOrder (p i)) = bcVotes p := by
    funext i; simpa only [abVotes_apply, bcVotes_apply] using rotate_ab (p i)
  have hbc (p : Profile n) : bcVotes (fun i => rotateOrder (p i)) = caVotes p := by
    funext i; simpa only [bcVotes_apply, caVotes_apply] using rotate_bc (p i)
  have hca (p : Profile n) : caVotes (fun i => rotateOrder (p i)) = abVotes p := by
    funext i; simpa only [caVotes_apply, abVotes_apply] using rotate_ca (p i)
  have h₁ := profile_sum_rotate (fun p => f (abVotes p) * f (bcVotes p))
  have h₂ := profile_sum_rotate (fun p => f (bcVotes p) * f (caVotes p))
  simp only [hab, hbc, hca] at h₁ h₂
  simp only [Finset.sum_add_distrib, h₂, h₁]
  nlinarith [expected_product_eq_corrFunc f]

/-- Uniform profile probabilities are normalized sums of indicators. -/
private lemma profile_probability {n : ℕ} (P : Profile n → Prop) [DecidablePred P] :
    ((PMF.uniformOfFintype (Profile n)).toMeasure {p | P p}).toReal =
      (1/6 : ℝ)^n * ∑ p : Profile n, if P p then 1 else 0 := by
  rw [PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  simp only [Fintype.card_subtype, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ]
  rw [Finset.sum_boole]
  push_cast
  rw [div_eq_mul_inv, one_div_pow]
  simp only [Set.mem_setOf_eq]
  ring

/-- The probability of a rational outcome is three quarters of one minus the
negative one-third stability. [OD14, §2.5, Kalai's formula]

**Proof sketch.** For three signs the rationality indicator is three quarters
minus one quarter of the sum of their pairwise products. Average over profiles
and use cyclic relabeling to identify the three expectations. -/
lemma condorcet_rationality_eq {n : ℕ} (f : BooleanFunc n) (hf : isPmOne f) :
    ((PMF.uniformOfFintype (Profile n)).toMeasure
      {p | ¬ (f (abVotes p) = f (bcVotes p) ∧ f (bcVotes p) = f (caVotes p))}).toReal =
      3 / 4 - 3 / 4 * corrFunc f := by
  classical
  rw [profile_probability]
  have hind (p : Profile n) :
      (if ¬ (f (abVotes p) = f (bcVotes p) ∧ f (bcVotes p) = f (caVotes p))
        then (1 : ℝ) else 0) =
      3 / 4 - (f (abVotes p) * f (bcVotes p) + f (bcVotes p) * f (caVotes p) +
        f (caVotes p) * f (abVotes p)) / 4 := by
    rcases hf (abVotes p) with h | h <;>
      rcases hf (bcVotes p) with h' | h' <;>
      rcases hf (caVotes p) with h'' | h'' <;> simp [h, h', h''] <;> norm_num
  simp_rw [hind]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Profile n) : ℝ) = (6 : ℝ)^n := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard]
  have hmass : (1/6 : ℝ)^n * 6^n = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((1/6 : ℝ)^n * 6^n) * (3/4) -
        ((1/6 : ℝ)^n * ∑ p : Profile n,
          (f (abVotes p) * f (bcVotes p) + f (bcVotes p) * f (caVotes p) +
            f (caVotes p) * f (abVotes p))) / 4 := by ring
    _ = _ := by rw [hmass, expected_product_cycle]; ring

/-- For an odd rule the negative one-third correlation is the negative of its
positive one-third stability. [OD14, §2.5; §11.7]

**Proof sketch.** Odd rules have no Fourier coefficients on even levels;
on odd levels negating the correlation negates each summand. -/
lemma corrFunc_eq_neg_noiseStability {n : ℕ} (f : BooleanFunc n) (hf : isOddFunc f) :
    corrFunc f = -noiseStability (1/3) f := by
  rw [corrFunc_eq, noiseStability_eq,
    stability_formula, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : Even S.card
  · rw [fourierCoeff_odd_even f hf S hS]; simp
  · rw [show (-1/3 : ℝ) = -(1/3) from by ring,
      (Nat.not_even_iff_odd.mp hS).neg_pow]
    ring

/-- The antisymmetric projection of a cube function. [OD14, §11.7] -/
private noncomputable def oddPart (f : BooleanFunc n) : BooleanFunc n :=
  fun x => (f x - f (fun i => !x i)) / 2

/-- Complementing every input multiplies a Fourier coefficient by its parity sign.
[OD14, §1.4] -/
private lemma fourierCoeff_flip (f : BooleanFunc n) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f (fun i => !x i)) S =
      (-1 : ℝ)^S.card * fourierCoeff f S := by
  simpa only [flipSet_univ, Finset.inter_univ] using
    fourierCoeff_comp_flipSet f Finset.univ S

/-- The odd part keeps precisely the Fourier coefficients of odd degree.
[OD14, §11.7]

**Proof sketch.** Linearity and the complementation formula show that the
coefficient is multiplied by one minus its parity sign, divided by two. -/
private lemma fourierCoeff_oddPart (f : BooleanFunc n) (S : Finset (Fin n)) :
    fourierCoeff (oddPart f) S = if Even S.card then 0 else fourierCoeff f S := by
  have hlinear : fourierCoeff (oddPart f) S =
      (fourierCoeff f S - fourierCoeff (fun x => f (fun i => !x i)) S) / 2 := by
    simp only [fourierCoeff_eq]
    change uniformWeight n * ∑ x, ((f x - f (fun i => !x i)) / 2) * chiS S x =
      (uniformWeight n * ∑ x, f x * chiS S x -
       uniformWeight n * ∑ x, f (fun i => !x i) * chiS S x) / 2
    simp_rw [div_mul_eq_mul_div, sub_mul]
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    ring
  rw [hlinear, fourierCoeff_flip]
  split_ifs with h
  · rw [h.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; ring

/-- The odd part of a sign-valued function takes values between minus one and one. -/
private lemma oddPart_bounds (f : BooleanFunc n) (hf : isPmOne f) :
    ∀ x, oddPart f x ∈ Set.Icc (-1 : ℝ) 1 := by
  intro x
  rcases hf x with h | h <;> rcases hf (fun i => !x i) with h' | h' <;>
    change -1 ≤ (f x - f (fun i => !x i)) / 2 ∧
      (f x - f (fun i => !x i)) / 2 ≤ 1 <;> rw [h, h'] <;> norm_num

/-- The odd part has mean zero because its constant Fourier coefficient vanishes. -/
private lemma oddPart_expect (f : BooleanFunc n) : expect (oddPart f) = 0 := by
  rw [← fourierCoeff_empty, fourierCoeff_oddPart, if_pos (by norm_num : Even (∅ : Finset (Fin n)).card)]

/-- Projecting onto odd Fourier levels cannot increase any coordinate influence. -/
private lemma oddPart_influence (f : BooleanFunc n) (i : Fin n) :
    influence i (oddPart f) ≤ influence i f := by
  simp only [influence_eq_sum_fourier, fourierCoeff_oddPart]
  apply Finset.sum_le_sum
  intro S _
  split_ifs <;> norm_num
  exact sq_nonneg _

/-- The odd projection preserves every nonnegative upper bound on maximum influence.

**Proof sketch.** Each individual influence decreases by deleting even Fourier
levels. Take the supremum, handling the empty set of coordinates separately. -/
private lemma oddPart_maxInfluence (f : BooleanFunc n) {τ : ℝ} (hτ : 0 ≤ τ)
    (hf : maxInfluence f ≤ τ) : maxInfluence (oddPart f) ≤ τ := by
  rw [maxInfluence_eq] at hf ⊢
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · simp only [Set.range_eq_empty, Real.sSup_empty]
    exact hτ
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [abs_of_nonneg (influence_nonneg _ _)]
    exact (oddPart_influence f i).trans
      ((le_abs_self _).trans ((le_csSup (Set.finite_range _).bddAbove
        (Set.mem_range_self i)).trans hf))

/-- Negative one-third correlation is bounded by positive stability of the odd part.
[OD14, §11.7]

**Proof sketch.** Even Fourier levels contribute nonpositively after negating the
negative-correlation sum. Odd levels agree with positive stability of the odd part. -/
private lemma neg_corr_le_oddPart_stability (f : BooleanFunc n) :
    -ArrowTheorem.corrFunc f ≤ noiseStability (1/3) (oddPart f) := by
  rw [corrFunc_eq, noiseStability_eq,
    stability_formula, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro S _
  rw [fourierCoeff_oddPart]
  split_ifs with h
  · rw [show (-1/3 : ℝ)^S.card = (1/3 : ℝ)^S.card by
      convert h.neg_pow (1/3 : ℝ) using 1; norm_num]
    norm_num only [zero_pow, zero_mul, mul_zero]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg (fourierCoeff f S)) (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/3) _))
  · rw [show (-1/3 : ℝ)^S.card = -(1/3 : ℝ)^S.card by
      convert (Nat.not_even_iff_odd.mp h).neg_pow (1/3 : ℝ) using 1; norm_num]
    ring_nf
    exact le_rfl

/-- No small-influence ±1-valued voting rule asymptotically exceeds majority's
three-candidate rationality. [OD14, §11.7, final application]
Oddness and unbiasedness are not required: the odd part controls the relevant
negative-correlation stability.

**Proof sketch.** Use Kalai's cycle formula in the existing voting model, bound
negative-correlation stability by positive-correlation stability of the odd
part, and apply balanced Majority Is Stablest at correlation one third. -/
theorem condorcet_rationality_small_influences :
    ∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧ ∀ {n : ℕ} (f : BooleanFunc n),
      isPmOne f → maxInfluence f ≤ τ →
        ((PMF.uniformOfFintype (ArrowTheorem.Profile n)).toMeasure
          {p | ¬ (f (ArrowTheorem.abVotes p) = f (ArrowTheorem.bcVotes p) ∧
            f (ArrowTheorem.bcVotes p) = f (ArrowTheorem.caVotes p))}).toReal ≤
          3 / 4 + 3 / (2 * Real.pi) * Real.arcsin (1 / 3) + η := by
  intro η hη
  obtain ⟨τ, hτ, hbound⟩ := majority_is_stablest
    (show (1/3 : ℝ) ∈ Set.Ioo (0:ℝ) 1 by norm_num) η hη
  refine ⟨τ, hτ, ?_⟩
  intro n f hf hinf
  have hstability := hbound (oddPart f) (oddPart_bounds f hf) (oddPart_expect f)
    (oddPart_maxInfluence f hτ.le hinf)
  rw [condorcet_rationality_eq f hf]
  have hcorr := neg_corr_le_oddPart_stability f
  have hscalar : (3/4 : ℝ) * ((2 / Real.pi) * Real.arcsin (1/3)) =
      3 / (2 * Real.pi) * Real.arcsin (1/3) := by ring
  nlinarith

/-- Odd majorities attain the limiting rationality in the small-influence
upper bound. [OD14, §11.7, final application; §2.5, Thm. 2.56]

**Proof sketch.** Majority is odd, so Kalai's formula is equality with its
positive one-third stability. Use the existing majority stability limit and
the scalar Sheppard formula. -/
theorem majority_condorcet_rationality_tendsto :
    Tendsto (fun k : ℕ =>
      ((PMF.uniformOfFintype (ArrowTheorem.Profile (2 * k + 1))).toMeasure
        {p | ¬ (majority k (ArrowTheorem.abVotes p) = majority k (ArrowTheorem.bcVotes p) ∧
          majority k (ArrowTheorem.bcVotes p) = majority k (ArrowTheorem.caVotes p))}).toReal)
      atTop (𝓝 (3 / 4 + 3 / (2 * Real.pi) * Real.arcsin (1 / 3))) := by
  obtain ⟨C, _, hC⟩ := majority_stability_limit
  have hlim := (hC (ρ := (1/3 : ℝ)) (by norm_num)).2.1
  simp_rw [condorcet_rationality_eq _ (majority_isPmOne _),
    corrFunc_eq_neg_noiseStability _ (majority_isOddFunc _), mul_neg, sub_neg_eq_add]
  have hscalar : (3/4 : ℝ) * ((2 / Real.pi) * Real.arcsin (1/3)) =
      3 / (2 * Real.pi) * Real.arcsin (1/3) := by ring
  convert tendsto_const_nhds.add (hlim.const_mul (3/4)) using 1
  rw [hscalar]

end BooleanAnalysis.GaussianSpace
