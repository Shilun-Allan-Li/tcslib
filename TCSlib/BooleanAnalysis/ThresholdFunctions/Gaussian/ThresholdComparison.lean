/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.RandomWindows
import Mathlib.Topology.Order.OrderClosed
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
/-!
# Scalar comparisons for independent threshold events

## Main definitions

This file introduces no definitions.

## Main results

* Uniform lower-half-line errors control open and closed interval probabilities.
* `abs_prod_abs_comparison_sub_le`: comparing absolute values under two
  independent product laws costs at most twice the sum of the scalar errors.
* `independent_abs_comparison_probability_le`: the same comparison for
  arbitrary independent measurable real variables.

Open and closed interval estimates are both retained so atoms and threshold
ties require no additional hypothesis. These estimates let the selector
decomposition of correlated Rademacher sums use one-dimensional normal
approximation instead of a general multivariate theorem.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*,
  Cambridge University Press, 2014, §5.2 (normal approximation).
-/

namespace BooleanAnalysis.ThresholdFunctions
/-- An additive upper bound comparing closed lower-half-line probabilities
also compares open lower-half-line probabilities, with the same error.

**Proof sketch.** An open lower half-line is the directed countable union
of closed lower half-lines with rational endpoints. Bound every term in
this union using the assumed closed-half-line estimate and monotonicity. -/
lemma measureReal_Iio_le_of_Iic_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t : ℝ, (μ (Iic t)).toReal ≤ (ν (Iic t)).toReal + δ) (a : ℝ) :
    (μ (Iio a)).toReal ≤ (ν (Iio a)).toReal + δ := by
  let I := {q : ℚ // (q : ℝ) < a}
  let A : I → Set ℝ := fun q => Iic (q : ℚ)
  have hA : (⋃ q, A q) = Iio a := by
    ext x
    simp only [mem_iUnion, A, mem_Iic, mem_Iio]
    constructor
    · rintro ⟨q, hq⟩
      exact hq.trans_lt q.property
    · intro hx
      obtain ⟨q, hxq, hqa⟩ := exists_rat_btwn hx
      exact ⟨⟨q,hqa⟩, hxq.le⟩
  have hd : Directed (· ⊆ ·) A := by
    intro q r
    refine ⟨⟨max (q : ℚ) r, ?_⟩, ?_, ?_⟩
    · change ((max (q : ℚ) r : ℚ) : ℝ) < a
      rw [Rat.cast_max]
      exact max_lt q.property r.property
    · apply Iic_subset_Iic.mpr
      exact_mod_cast le_max_left (q : ℚ) r
    · apply Iic_subset_Iic.mpr
      exact_mod_cast le_max_right (q : ℚ) r
  have hle : μ (Iio a) ≤ ENNReal.ofReal ((ν (Iio a)).toReal + δ) := by
    conv_lhs => rw [← hA, hd.measure_iUnion]
    apply iSup_le
    intro q
    apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (add_nonneg ENNReal.toReal_nonneg hδ)]
    calc
      _ ≤ (ν (Iic (q : ℚ))).toReal + δ := h _
      _ ≤ _ := add_le_add_right (measureReal_mono (Iic_subset_Iio.mpr q.property)) δ
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hle |>.trans_eq
    (ENNReal.toReal_ofReal (add_nonneg ENNReal.toReal_nonneg hδ))

/-- Uniform error at most `δ` for lower closed half-lines implies error at
most `2δ` for every closed bounded interval; atoms are allowed.

**Proof sketch.** Transfer the two one-sided bounds to the open lower
half-line at the left endpoint. Subtract it from the closed lower half-line
at the right endpoint and add the endpoint errors. -/
lemma abs_measureReal_Icc_sub_le_of_Iic {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t : ℝ, |(μ (Iic t)).toReal - (ν (Iic t)).toReal| ≤ δ)
    {a b : ℝ} (hab : a ≤ b) :
    |(μ (Icc a b)).toReal - (ν (Icc a b)).toReal| ≤ 2*δ := by
  have hstrict₁ := measureReal_Iio_le_of_Iic_le (μ := μ) (ν := ν) hδ (fun t => by
    have ht := (abs_le.mp (h t)).2
    linarith) a
  have hstrict₂ := measureReal_Iio_le_of_Iic_le (μ := ν) (ν := μ) hδ (fun t => by
    have ht := (abs_le.mp (h t)).1
    linarith) a
  have hformula (κ : Measure ℝ) [IsProbabilityMeasure κ] :
      (κ (Icc a b)).toReal = (κ (Iic b)).toReal - (κ (Iio a)).toReal := by
    have he : Iic b \ Iio a = Icc a b := by
      ext x
      simp only [mem_diff, mem_Iic, mem_Iio, not_lt, mem_Icc]
      exact and_comm
    have hsub : Iio a ⊆ Iic b := fun _ hx => hx.le.trans hab
    rw [← he, ← measureReal_def, measureReal_diff (μ := κ) hsub measurableSet_Iio]
    rfl
  rw [hformula μ, hformula ν, abs_le]
  have hb := abs_le.mp (h b)
  constructor <;> linarith

/-- A uniform bound on the difference of section probabilities bounds the
difference of the corresponding product-measure event probabilities.

**Proof sketch.** Fubini expresses each event probability as the integral
of its section probabilities against the common first marginal. Subtract
the integrals, bound the absolute integral by the integral of the absolute
value, and apply the uniform section bound. -/
lemma abs_prod_measureReal_sub_le_of_sections {μ ν κ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) {C : ℝ}
    (h : ∀ x, |(μ {y | (x,y) ∈ A}).toReal -
      (ν {y | (x,y) ∈ A}).toReal| ≤ C) :
    |((κ.prod μ) A).toReal - ((κ.prod ν) A).toReal| ≤ C := by
  have hSection (x : ℝ) : MeasurableSet {y | (x,y) ∈ A} :=
    hA.preimage (measurable_const.prodMk measurable_id)
  have hF (τ : Measure ℝ) [IsProbabilityMeasure τ] :
      Integrable (A.indicator (fun _ => (1 : ℝ))) (κ.prod τ) :=
    (integrable_const 1).indicator hA
  have hInner (τ : Measure ℝ) (x : ℝ) :
      (∫ y, A.indicator (fun _ => (1 : ℝ)) (x,y) ∂τ) =
        (τ {y | (x,y) ∈ A}).toReal := by
    change (∫ y, {y | (x,y) ∈ A}.indicator (fun _ => (1 : ℝ)) y ∂τ) = _
    simpa only [measureReal_def, smul_eq_mul, mul_one] using
      integral_indicator_const (μ := τ) (1 : ℝ) (hSection x)
  have hIdent (τ : Measure ℝ) [IsProbabilityMeasure τ] :
      ((κ.prod τ) A).toReal = ∫ x, (τ {y | (x,y) ∈ A}).toReal ∂κ := by
    calc
      _ = ∫ p, A.indicator (fun _ => (1 : ℝ)) p ∂(κ.prod τ) := by
        simpa only [measureReal_def, smul_eq_mul, mul_one] using
          (integral_indicator_const (μ := κ.prod τ) (1 : ℝ) hA).symm
      _ = _ := by rw [integral_prod _ (hF τ)]; simp_rw [hInner]
  have hP (τ : Measure ℝ) [IsProbabilityMeasure τ] :
      Integrable (fun x => (τ {y | (x,y) ∈ A}).toReal) κ := by
    have hi := (hF τ).integral_prod_left
    simpa only [hInner] using hi
  rw [hIdent μ, hIdent ν, ← integral_sub (hP μ) (hP ν)]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ _x : ℝ, C ∂κ := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun x => abs_nonneg _
      · exact integrable_const _
      · exact Eventually.of_forall h
    _ = _ := by simp

/-- Uniform error at most `δ` for lower closed half-lines implies error at
most `2δ` for every open bounded interval; atoms are allowed.

**Proof sketch.** For distinct ordered endpoints, subtract the closed
lower half-line at the left endpoint from the open one at the right endpoint.
At equal endpoints both intervals are empty. -/
lemma abs_measureReal_Ioo_sub_le_of_Iic {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t : ℝ, |(μ (Iic t)).toReal - (ν (Iic t)).toReal| ≤ δ)
    {a b : ℝ} (hab : a ≤ b) :
    |(μ (Ioo a b)).toReal - (ν (Ioo a b)).toReal| ≤ 2*δ := by
  rcases hab.eq_or_lt with rfl | hab
  · simp only [Ioo_self, measure_empty, ENNReal.toReal_zero, sub_self, abs_zero]
    positivity
  have hstrict₁ := measureReal_Iio_le_of_Iic_le (μ := μ) (ν := ν) hδ (fun t => by
    have ht := (abs_le.mp (h t)).2
    linarith) b
  have hstrict₂ := measureReal_Iio_le_of_Iic_le (μ := ν) (ν := μ) hδ (fun t => by
    have ht := (abs_le.mp (h t)).1
    linarith) b
  have hformula (κ : Measure ℝ) [IsProbabilityMeasure κ] :
      (κ (Ioo a b)).toReal = (κ (Iio b)).toReal - (κ (Iic a)).toReal := by
    have he : Iio b \ Iic a = Ioo a b := by
      ext x
      simp only [mem_diff, mem_Iic, mem_Iio, not_le, mem_Ioo]
      exact and_comm
    have hsub : Iic a ⊆ Iio b := fun _ hx => hx.trans_lt hab
    rw [← he, ← measureReal_def, measureReal_diff (μ := κ) hsub measurableSet_Iic]
    rfl
  rw [hformula μ, hformula ν, abs_le]
  have hb := abs_le.mp (h a)
  constructor <;> linarith

/-- Changing the tested marginal by at most `δ` in every lower-half-line
probability changes the probability of a closed independent random window
by at most `2δ`. Its radius law is arbitrary. -/
lemma abs_prod_closed_window_sub_le {μ ν κ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t : ℝ, |(μ (Iic t)).toReal - (ν (Iic t)).toReal| ≤ δ) (z : ℝ) :
    |((κ.prod μ) {p | |p.2-z| ≤ |p.1|}).toReal -
      ((κ.prod ν) {p | |p.2-z| ≤ |p.1|}).toReal| ≤ 2*δ := by
  apply abs_prod_measureReal_sub_le_of_sections
    (measurableSet_le (continuous_abs.measurable.comp (measurable_snd.sub_const z))
      (continuous_abs.measurable.comp measurable_fst))
  intro x
  change |(μ {y | |y-z| ≤ |x|}).toReal - (ν {y | |y-z| ≤ |x|}).toReal| ≤ 2*δ
  have he : {y : ℝ | |y-z| ≤ |x|} = Icc (z-|x|) (z+|x|) := by
    ext y
    simp only [mem_setOf_eq, mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  simpa only [mem_setOf_eq, he] using
    abs_measureReal_Icc_sub_le_of_Iic hδ h (show z-|x| ≤ z+|x| by linarith [abs_nonneg x])

/-- Changing the tested marginal by at most `δ` in every lower-half-line
probability changes the probability of an open independent random window
by at most `2δ`. Its radius law is arbitrary. -/
lemma abs_prod_open_window_sub_le {μ ν κ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t : ℝ, |(μ (Iic t)).toReal - (ν (Iic t)).toReal| ≤ δ) (z : ℝ) :
    |((κ.prod μ) {p | |p.2-z| < |p.1|}).toReal -
      ((κ.prod ν) {p | |p.2-z| < |p.1|}).toReal| ≤ 2*δ := by
  apply abs_prod_measureReal_sub_le_of_sections
    (measurableSet_lt (continuous_abs.measurable.comp (measurable_snd.sub_const z))
      (continuous_abs.measurable.comp measurable_fst))
  intro x
  change |(μ {y | |y-z| < |x|}).toReal - (ν {y | |y-z| < |x|}).toReal| ≤ 2*δ
  have he : {y : ℝ | |y-z| < |x|} = Ioo (z-|x|) (z+|x|) := by
    ext y
    simp only [mem_setOf_eq, mem_Ioo, abs_lt]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  simpa only [mem_setOf_eq, he] using
    abs_measureReal_Ioo_sub_le_of_Iic hδ h (show z-|x| ≤ z+|x| by linarith [abs_nonneg x])

/-- Changing the radius marginal by at most `δ` in lower-half-line
probabilities changes the centered closed-window probability by at most `2δ`.

**Proof sketch.** Swap the product coordinates. For each fixed tested
argument, the admissible radius values are the complement of an open
symmetric interval. The open-interval comparison bounds each section. -/
lemma abs_prod_radius_window_sub_le {μ ν κ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t : ℝ, |(μ (Iic t)).toReal - (ν (Iic t)).toReal| ≤ δ) :
    |((μ.prod κ) {p | |p.2| ≤ |p.1|}).toReal -
      ((ν.prod κ) {p | |p.2| ≤ |p.1|}).toReal| ≤ 2*δ := by
  let A : Set (ℝ × ℝ) := {p | |p.2| ≤ |p.1|}
  let B : Set (ℝ × ℝ) := {p | |p.1| ≤ |p.2|}
  have hA : MeasurableSet A := measurableSet_le
    (continuous_abs.measurable.comp measurable_snd) (continuous_abs.measurable.comp measurable_fst)
  have hB : MeasurableSet B := measurableSet_le
    (continuous_abs.measurable.comp measurable_fst) (continuous_abs.measurable.comp measurable_snd)
  have hSwap (τ : Measure ℝ) [IsProbabilityMeasure τ] :
      ((τ.prod κ) A).toReal = ((κ.prod τ) B).toReal := by
    rw [← Measure.prod_swap (μ := κ) (ν := τ), Measure.map_apply measurable_swap hA]
    rfl
  change |((μ.prod κ) A).toReal - ((ν.prod κ) A).toReal| ≤ _
  rw [hSwap μ, hSwap ν]
  apply abs_prod_measureReal_sub_le_of_sections hB
  intro x
  have he : {y : ℝ | (x,y) ∈ B} = (Ioo (-|x|) |x|)ᶜ := by
    ext y
    simp only [B, mem_setOf_eq, mem_compl_iff, mem_Ioo, ← abs_lt, not_lt]
  rw [he]
  have hμ := measureReal_compl (μ := μ) (measurableSet_Ioo : MeasurableSet (Ioo (-|x|) |x|))
  have hν := measureReal_compl (μ := ν) (measurableSet_Ioo : MeasurableSet (Ioo (-|x|) |x|))
  simp only [measureReal_univ_eq_one] at hμ hν
  rw [← measureReal_def, ← measureReal_def, hμ, hν]
  have hI := abs_measureReal_Ioo_sub_le_of_Iic hδ h (show -|x| ≤ |x| by linarith [abs_nonneg x])
  simpa only [measureReal_def, sub_sub_sub_cancel_left, abs_sub_comm] using hI

/-- For two pairs of independent real laws, the probability of comparing
their absolute values changes by at most twice the sum of their uniform
lower-half-line errors.

**Proof sketch.** Change the tested marginal, then change the radius
marginal, and add the two bounds by the triangle inequality. -/
lemma abs_prod_abs_comparison_sub_le {μ₁ μ₂ ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h₁ : ∀ t : ℝ, |(μ₁ (Iic t)).toReal - (ν₁ (Iic t)).toReal| ≤ δ₁)
    (h₂ : ∀ t : ℝ, |(μ₂ (Iic t)).toReal - (ν₂ (Iic t)).toReal| ≤ δ₂) :
    |((μ₁.prod μ₂) {p | |p.2| ≤ |p.1|}).toReal -
      ((ν₁.prod ν₂) {p | |p.2| ≤ |p.1|}).toReal| ≤ 2*(δ₁+δ₂) := by
  have hFirst := abs_prod_closed_window_sub_le (κ := μ₁) hδ₂ h₂ 0
  simp only [sub_zero] at hFirst
  have hSecond := abs_prod_radius_window_sub_le (κ := ν₂) hδ₁ h₁
  calc
    _ ≤ |((μ₁.prod μ₂) {p | |p.2| ≤ |p.1|}).toReal -
          ((μ₁.prod ν₂) {p | |p.2| ≤ |p.1|}).toReal| +
        |((μ₁.prod ν₂) {p | |p.2| ≤ |p.1|}).toReal -
          ((ν₁.prod ν₂) {p | |p.2| ≤ |p.1|}).toReal| := abs_sub_le _ _ _
    _ ≤ 2*δ₂ + 2*δ₁ := add_le_add hFirst hSecond
    _ = _ := by ring

/-- An event of two independent measurable real variables has the same
probability under their joint realization and the product of their laws. -/
lemma independent_pair_probability_eq_prod {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    (μ {ω | (X ω,Y ω) ∈ A}).toReal = (((μ.map X).prod (μ.map Y)) A).toReal := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hInd
  rw [← hmap, Measure.map_apply (hX.prodMk hY) hA]
  rfl

/-- If independent real variables have lower-half-line errors at most
`δ₁` and `δ₂` from two comparison laws, their absolute-value comparison
probability differs from the product-law value by at most `2(δ₁+δ₂)`.
This statement permits atoms in every law. [OD14, §5.2], the scalar
comparison step used to reduce a quadrant approximation to one-dimensional
normal approximation.

**Proof sketch.** Independence identifies the joint law with the product of
its marginals. Compare one marginal at a time using the absolute-window
comparison theorem, then add the two errors. -/
lemma independent_abs_comparison_probability_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ)
    (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h₁ : ∀ t : ℝ, |(μ {ω | X ω ≤ t}).toReal - (ν₁ (Iic t)).toReal| ≤ δ₁)
    (h₂ : ∀ t : ℝ, |(μ {ω | Y ω ≤ t}).toReal - (ν₂ (Iic t)).toReal| ≤ δ₂) :
    |(μ {ω | |Y ω| ≤ |X ω|}).toReal -
      ((ν₁.prod ν₂) {p | |p.2| ≤ |p.1|}).toReal| ≤ 2*(δ₁+δ₂) := by
  letI := μ.isProbabilityMeasure_map hX.aemeasurable
  letI := μ.isProbabilityMeasure_map hY.aemeasurable
  have hA : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ |p.1|} :=
    measurableSet_le (continuous_abs.measurable.comp measurable_snd)
      (continuous_abs.measurable.comp measurable_fst)
  have hEq := independent_pair_probability_eq_prod μ hX hY hInd hA
  simp only [mem_setOf_eq] at hEq
  rw [hEq]
  apply abs_prod_abs_comparison_sub_le hδ₁ hδ₂
  · intro t
    rw [Measure.map_apply hX measurableSet_Iic]
    exact h₁ t
  · intro t
    rw [Measure.map_apply hY measurableSet_Iic]
    exact h₂ t
end BooleanAnalysis.ThresholdFunctions

