/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.GaussianRounding
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.GaussianSampler

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Rounding unit vectors with finite random bits

## Main definitions

The sampled direction uses a fixed rational table independently in each coordinate.

## Main results

A dimension-independent block size suffices to approximate the Gaussian
separation probabilities to any fixed positive tolerance.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §11.7, (11.34)–(11.35), with explicit sampling error.
-/

open MeasureTheory ProbabilityTheory

namespace BooleanAnalysis.GaussianSpace.MaxCut

open ThresholdFunctions

private local instance : IsProbabilityMeasure standardGaussianMeasure := by
  rw [standardGaussianMeasure_eq]
  infer_instance

/-- Projecting independent copies of a centered error onto a unit vector
preserves the second moment.
**Proof sketch.** The projected error is centered. Independence eliminates
the cross terms in its variance and the squared coefficients sum to one. -/
lemma projection_error_moments {n : ℕ} (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (e : ℝ → ℝ) (he : MemLp e 2 standardGaussianMeasure)
    (h0 : (∫ x, e x ∂standardGaussianMeasure) = 0) :
    let μ := Measure.pi fun _ : Fin n => standardGaussianMeasure
    let E := fun g : Fin n → ℝ => ∑ i, a i * e (g i)
    MemLp E 2 μ ∧ (∫ g, E g ∂μ) = 0 ∧ variance E μ = ∫ x, e x ^ 2 ∂standardGaussianMeasure := by
  let μ := Measure.pi fun _ : Fin n => standardGaussianMeasure
  let X := fun i (g : Fin n → ℝ) => a i * e (g i)
  have hm := he.aestronglyMeasurable.aemeasurable
  have hX (i : Fin n) : MemLp (X i) 2 μ :=
    (he.comp_measurePreserving (measurePreserving_eval _ i)).const_mul (a i)
  refine ⟨memLp_finset_sum Finset.univ (fun i _ => hX i), ?_, ?_⟩
  · change (∫ g, ∑ i, X i g ∂μ) = 0
    rw [integral_finset_sum _ (fun i _ => (hX i).integrable (by norm_num))]
    apply Finset.sum_eq_zero
    intro i _
    dsimp only [X]
    rw [integral_const_mul, ← integral_map (measurePreserving_eval
      (fun _ : Fin n => standardGaussianMeasure) i).measurable.aemeasurable
        (by rw [(measurePreserving_eval _ i).map_eq]; exact he.aestronglyMeasurable),
      (measurePreserving_eval _ i).map_eq, h0, mul_zero]
  · have hi : iIndepFun X μ := iIndepFun_pi (X := fun i x => a i * e x)
      (fun i => hm.const_mul (a i))
    change variance (fun g => ∑ i, X i g) μ = _
    rw [show (fun g => ∑ i, X i g) = ∑ i, X i by ext; rw [Finset.sum_apply],
      IndepFun.variance_sum (fun i _ => hX i) (fun i _ j _ hij => hi.indepFun hij)]
    calc
      _ = ∑ i, a i ^ 2 * variance e standardGaussianMeasure := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [X]
        rw [variance_mul, (measurePreserving_eval
          (fun _ : Fin n => standardGaussianMeasure) i).variance_fun_comp hm]
      _ = _ := by rw [← Finset.sum_mul, ha, one_mul, variance_eq_integral hm, h0]; simp


/-- Replacing each Gaussian coordinate by a coupled sample changes the sign
of a unit projection only rarely. [OD14, §11.7, (11.34), finite-precision variant]

**Proof sketch.** A sign change requires either a true projection within t of
zero or a projected error of magnitude at least t. Bound the first event by
the Gaussian density and the second by Chebyshev's inequality. -/
lemma projection_sign_error {n : ℕ} (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (q : ℝ → ℝ) (he : MemLp (fun x => q x - x) 2 standardGaussianMeasure)
    (h0 : (∫ x, q x - x ∂standardGaussianMeasure) = 0) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin n => standardGaussianMeasure).real
      {g | decide (0 ≤ ∑ i, a i * g i) ≠ decide (0 ≤ ∑ i, a i * q (g i))} ≤
      standardGaussianPDF 0 * (t - -t) +
        (∫ x, (q x - x) ^ 2 ∂standardGaussianMeasure) / t ^ 2 := by
  let μ := Measure.pi fun _ : Fin n => standardGaussianMeasure
  let X := fun g : Fin n → ℝ => ∑ i, a i * g i
  let E := fun g : Fin n → ℝ => ∑ i, a i * (q (g i) - g i)
  obtain ⟨hm, hz, hv⟩ := projection_error_moments a ha _ he h0
  have htail : μ.real {g | t ≤ |E g|} ≤ variance E μ / t ^ 2 := by
    have h := meas_ge_le_variance_div_sq hm ht
    simp only [hz, sub_zero] at h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))).le
  refine (measureReal_mono (s₂ := X ⁻¹' Set.Icc (-t) t ∪ {g | t ≤ |E g|}) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add ?_ (htail.trans_eq (by rw [← hv]))))
  · intro g hg
    change X g ∈ Set.Icc (-t) t ∨ t ≤ |E g|
    have hsum : E g = (∑ i, a i * q (g i)) - X g := by
      simp only [E, X, mul_sub, Finset.sum_sub_distrib]
    by_contra! h
    have hE := abs_lt.mp h.2
    change decide (0 ≤ X g) ≠ decide (0 ≤ ∑ i, a i * q (g i)) at hg
    apply hg
    simp only [decide_eq_decide]
    rcases not_and_or.mp (show ¬ (-t ≤ X g ∧ X g ≤ t) from h.1) with hneg | hpos
    · exact iff_of_false (by linarith) (by linarith)
    · exact iff_of_true (by linarith) (by linarith)
  · rw [(measurePreserving_gaussianProjection a ha).measureReal_preimage
      measurableSet_Icc.nullMeasurableSet]
    exact standardGaussianMeasure_Icc_le (by linarith)


/-- The loss of disagreement probability is at most the sum of the two
endpoint error probabilities, by the union bound. -/
private lemma disagreement_loss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B A' B' : Ω → Bool) :
    μ.real {x | A x ≠ B x} ≤ μ.real {x | A' x ≠ B' x} +
      (μ.real {x | A x ≠ A' x} + μ.real {x | B x ≠ B' x}) := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_union_le _ _)))
  intro x
  simp only [Set.mem_setOf_eq, Set.mem_union]
  grind

/-- The exact Gaussian disagreement probability in event form.
[OD14, (11.34)] -/
private lemma gaussian_separation {n : ℕ} (a b : Fin n → ℝ)
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1) :
    (Measure.pi fun _ : Fin n => standardGaussianMeasure).real
      {g | decide (0 ≤ ∑ i, a i * g i) ≠ decide (0 ≤ ∑ i, b i * g i)} =
        Real.arccos (∑ i, a i * b i) / Real.pi := by
  rw [← integral_gaussianProjection_disagreement a b ha hb, ← integral_indicator_one]
  · simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  · have hm (c : Fin n → ℝ) :
        MeasurableSet {g : Fin n → ℝ | 0 ≤ ∑ i, c i * g i} :=
      measurableSet_le measurable_const (by fun_prop)
    convert (hm a).symmDiff (hm b) using 1
    ext g
    simp only [Set.mem_setOf_eq, Set.mem_symmDiff, ne_eq, decide_eq_decide]
    tauto

/-- One k-bit table lookup per coordinate is exactly uniform on the
product of the index sets.
**Proof sketch.** Use the block equivalence to reindex the cube expectation
and compute the equal singleton masses of the product measure. -/
private lemma uniform_blocks {n k : ℕ}
    (e : BoolCube (n * k) ≃ (Fin n → Fin (2 ^ k)))
    (S : Set (Fin n → Fin (2 ^ k))) [DecidablePred (· ∈ S)] :
    (Measure.pi fun _ : Fin n => (PMF.uniformOfFintype (Fin (2 ^ k))).toMeasure).real S =
      expect (fun r => if e r ∈ S then 1 else 0) := by
  rw [← integral_indicator_one (MeasurableSet.of_discrete : MeasurableSet S),
    integral_fintype _ Integrable.of_finite, expect_eq_fintypeExpect,
    Fintype.expect_equiv e _ (fun x => if x ∈ S then (1 : ℝ) else 0) (fun _ => rfl),
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Set.indicator]

/-- A fixed rational table with independent uniform indices separates every
pair of unit vectors with probability at least their normalized angle minus δ.
[OD14, §11.7, (11.34), with explicit finite sampling]

**Proof sketch.** Allocate half the allowed loss to each endpoint, split
equally between the small-ball and tail estimates. Couple the table indices
to the independent Gaussian coordinates and apply the sign error bound.
The product of the uniform index laws is precisely the law of the bit blocks. -/
theorem exists_finite_direction (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (q : Fin (2 ^ k) → ℚ), ∀ {n : ℕ}
      (e : BoolCube (n * k) ≃ (Fin n → Fin (2 ^ k))) (a b : Fin n → ℝ),
      (∑ i, a i ^ 2) = 1 → (∑ i, b i ^ 2) = 1 →
      Real.arccos (∑ i, a i * b i) / Real.pi - δ ≤
        expect (fun r =>
          if decide (0 ≤ ∑ i, a i * (q (e r i) : ℝ)) ≠
             decide (0 ≤ ∑ i, b i * (q (e r i) : ℝ)) then 1 else 0) := by
  have hp := standardGaussianPDF_pos 0
  let t := δ / (8 * standardGaussianPDF 0)
  have ht : 0 < t := by dsimp only [t]; positivity
  obtain ⟨k, q, f, hf, hm, hz, hv⟩ :=
    exists_gaussian_table (δ / 4 * t ^ 2) (by positivity)
  refine ⟨k, q, ?_⟩
  intro n e a b ha hb
  let μ := Measure.pi fun _ : Fin n => standardGaussianMeasure
  let A := fun (c g : Fin n → ℝ) => decide (0 ≤ ∑ i, c i * g i)
  let B := fun (c : Fin n → ℝ) (u : Fin n → Fin (2 ^ k)) =>
    decide (0 ≤ ∑ i, c i * (q (u i) : ℝ))
  let F := fun (g : Fin n → ℝ) (i : Fin n) => f (g i)
  have herr (c : Fin n → ℝ) (hc : ∑ i, c i ^ 2 = 1) :
      μ.real {g | A c g ≠ B c (F g)} ≤ δ / 2 := by
    refine (projection_sign_error c hc (fun x => q (f x)) hm hz ht).trans ?_
    have hsmall : standardGaussianPDF 0 * (t - -t) = δ / 4 := by
      dsimp only [t]
      field_simp
      ring
    rw [hsmall]
    linarith [(div_lt_iff₀ (sq_pos_of_pos ht)).mpr hv]
  let S := {u | B a u ≠ B b u}
  have hF := measurePreserving_pi (fun _ : Fin n => standardGaussianMeasure)
    (fun _ => (PMF.uniformOfFintype (Fin (2 ^ k))).toMeasure)
    (f := fun _ => f) (fun _ => hf)
  have hloss : μ.real {g | A a g ≠ A b g} ≤ μ.real (F ⁻¹' S) + (δ / 2 + δ / 2) :=
    (disagreement_loss μ (A a) (A b) (B a ∘ F) (B b ∘ F)).trans
      (add_le_add le_rfl (add_le_add (herr a ha) (herr b hb)))
  rw [show μ.real {g | A a g ≠ A b g} = _ from gaussian_separation a b ha hb,
    show μ.real (F ⁻¹' S) = _ from hF.measureReal_preimage
      (MeasurableSet.of_discrete : MeasurableSet S).nullMeasurableSet,
    uniform_blocks e S, add_halves] at hloss
  exact sub_le_iff_le_add.mpr hloss


/-- Clearing the denominators of a finite table scales all entries by the
same positive factor. -/
private lemma clear_table {ι : Type} [Fintype ι] (q : ι → ℚ) :
    ∃ (d : ℝ) (z : ι → ℤ), 0 < d ∧ ∀ j, (z j : ℝ) = d * q j := by
  let D := ∏ i, (q i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (q i).den_pos
  suffices ∀ j, ∃ z : ℤ, (z : ℝ) = (D : ℝ) * q j by
    choose z hz using this
    exact ⟨D, z, by positivity, hz⟩
  intro j
  obtain ⟨c, hc⟩ := show (q j).den ∣ D from
    Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  refine ⟨(c : ℤ) * (q j).num, ?_⟩
  rw [hc, Rat.cast_def]
  push_cast
  have := (q j).den_pos
  field_simp

/-- For every fixed precision there is a single integer table on bit blocks
whose independent entries give the normalized angle lower bound, up to that
precision, for every dimension. [OD14, (11.34), finite-precision variant]

**Proof sketch.** Number the possible blocks by a fixed bijection. Clear all
table denominators at once. The common positive scaling preserves every
projection sign, including the convention at zero. -/
theorem exists_integer_direction (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (z : BoolCube k → ℤ), ∀ {n : ℕ} (a b : Fin n → ℝ),
      (∑ i, a i ^ 2) = 1 → (∑ i, b i ^ 2) = 1 →
      Real.arccos (∑ i, a i * b i) / Real.pi - δ ≤
        expect (n := n * k) (fun r =>
          let g := fun i : Fin n => (z (fun j => r (finProdFinEquiv (i, j))) : ℝ)
          if decide (0 ≤ ∑ i, a i * g i) ≠ decide (0 ≤ ∑ i, b i * g i) then 1 else 0) := by
  obtain ⟨k, q, hq⟩ := exists_finite_direction δ hδ
  obtain ⟨d, z, hd, hz⟩ := clear_table q
  let e : BoolCube k ≃ Fin (2 ^ k) := Fintype.equivFinOfCardEq
    (by simp)
  refine ⟨k, z ∘ e, ?_⟩
  intro n a b ha hb
  let blocks : BoolCube (n * k) ≃ (Fin n → Fin (2 ^ k)) :=
    ((finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans
      (Equiv.curry (Fin n) (Fin k) Bool)).trans (Equiv.piCongrRight fun _ => e)
  refine (hq blocks a b ha hb).trans_eq ?_
  apply congrArg (expect (n := n * k))
  funext r
  have hsign (c : Fin n → ℝ) :
      (0 ≤ ∑ i, c i * (z (blocks r i) : ℝ)) ↔
        0 ≤ ∑ i, c i * (q (blocks r i) : ℝ) := by
    simp_rw [hz, mul_left_comm (c _) d, ← Finset.mul_sum, mul_nonneg_iff_of_pos_left hd]
  change _ = if decide (0 ≤ ∑ i, a i * (z (blocks r i) : ℝ)) ≠
    decide (0 ≤ ∑ i, b i * (z (blocks r i) : ℝ)) then 1 else 0
  simp only [hsign]

end BooleanAnalysis.GaussianSpace.MaxCut
