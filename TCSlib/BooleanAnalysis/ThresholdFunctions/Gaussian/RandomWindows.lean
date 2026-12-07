/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Prod
set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Independent random windows

## Main definitions

This file introduces no definitions. Its interval events have center `z`
and random radius `|X|`, independent of the variable `Y` being tested.

## Main results

* `integral_comp_pair_of_independent`: integration of a joint function against
  independent variables equals iterated integration against their laws.
* `independent_random_window_integral_le`: deterministic interval probability
  bounds imply weighted bounds for independent random windows.
* The probability and square-weighted bounds specialize the general weight.

These conditional window estimates support the indicator remainders in the
independent-sum proof of the Berry--Esseen theorem. The weighted formulation
is technical generality; it avoids separate proofs for the weights one and
the square.

## References

* [CGS11] Louis H. Y. Chen, Larry Goldstein, and Qi-Man Shao,
  *Normal Approximation by Stein's Method*, Springer, 2011, Chapter 2,
  §2.3.1 (independent sums).
-/

open MeasureTheory ProbabilityTheory Set

namespace BooleanAnalysis.ThresholdFunctions

/-- Integrating a constant on the symmetric window of center `z` and radius
`r` gives that constant times the mass of `[z-r,z+r]`. The identity also
holds when the radius is negative, when both sets are empty. -/
lemma integral_indicator_abs_sub_le (μ : Measure ℝ) (z r c : ℝ) :
    (∫ y, {y | |y-z| ≤ r}.indicator (fun _ => c) y ∂μ) =
      (μ (Icc (z-r) (z+r))).toReal * c := by
  have he : {y : ℝ | |y-z| ≤ r} = Icc (z-r) (z+r) := by
    ext y
    simp only [mem_setOf_eq, mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [he, integral_indicator_const c measurableSet_Icc, smul_eq_mul, measureReal_def]

/-- The expectation of an integrable function of two independent real
variables equals its iterated integral against their marginal laws.

**Proof sketch.** Independence identifies the joint law with the product of
the marginal laws. Change variables to the joint law and apply Fubini. -/
lemma integral_comp_pair_of_independent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ)
    {F : ℝ × ℝ → ℝ} (hF : Integrable F ((μ.map X).prod (μ.map Y))) :
    (∫ ω, F (X ω, Y ω) ∂μ) =
      ∫ x, ∫ y, F (x, y) ∂(μ.map Y) ∂(μ.map X) := by
  letI := μ.isProbabilityMeasure_map hX.aemeasurable
  letI := μ.isProbabilityMeasure_map hY.aemeasurable
  have hmap : μ.map (fun ω => (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hInd
  rw [← integral_prod _ hF, ← hmap]
  exact (integral_map (hX.prodMk hY).aemeasurable
    (by rw [hmap]; exact hF.aestronglyMeasurable)).symm
/-- If the probability that `Y` belongs to a deterministic interval of length
`L` is at most `c * L + d`, then its independent random window of radius
`|X|`, weighted by a nonnegative `w(X)`, has expectation at most
`2 * c * E[w(X) * |X|] + d * E[w(X)]`.
[CGS11, §2.3.1], formulated with a general integrable nonnegative weight.

**Proof sketch.** Integrate against the product of the marginal laws.
For each fixed radius, the inner integral is the interval probability times
the weight. Apply the deterministic bound and integrate the resulting two
moment terms. -/
lemma independent_random_window_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ)
    (w : ℝ → ℝ) (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hWeight : Integrable (fun ω => w (X ω)) μ)
    (hProd : Integrable (fun ω => w (X ω) * |X ω|) μ) {c d : ℝ}
    (hBound : ∀ a b : ℝ, a ≤ b →
      (μ {ω | Y ω ∈ Set.Icc a b}).toReal ≤ c * (b-a) + d)
    (z : ℝ) :
    (∫ ω, {ω | |Y ω-z| ≤ |X ω|}.indicator (fun ω => w (X ω)) ω ∂μ) ≤
      2*c*(∫ ω, w (X ω) * |X ω| ∂μ)+d*(∫ ω, w (X ω) ∂μ) := by
  letI := μ.isProbabilityMeasure_map hX.aemeasurable
  letI := μ.isProbabilityMeasure_map hY.aemeasurable
  let A : Set (ℝ × ℝ) := {p | |p.2-z| ≤ |p.1|}
  have hA : MeasurableSet A := measurableSet_le
    (continuous_abs.measurable.comp (measurable_snd.sub_const z))
    (continuous_abs.measurable.comp measurable_fst)
  have hMapWeight : Integrable w (μ.map X) :=
    (integrable_map_measure hw.aestronglyMeasurable hX.aemeasurable).mpr hWeight
  have hMapProd : Integrable (fun x : ℝ => w x * |x|) (μ.map X) :=
    (integrable_map_measure (hw.mul continuous_abs.measurable).aestronglyMeasurable hX.aemeasurable).mpr hProd
  have hF : Integrable (A.indicator (fun p => w p.1))
      ((μ.map X).prod (μ.map Y)) := (hMapWeight.comp_fst (μ.map Y)).indicator hA
  have hid := integral_comp_pair_of_independent μ hX hY hInd hF
  have hEvent : (∫ ω, A.indicator (fun p => w p.1) (X ω,Y ω) ∂μ) =
      (∫ ω, {ω | |Y ω-z| ≤ |X ω|}.indicator (fun ω => w (X ω)) ω ∂μ) := by
    rfl
  rw [hEvent] at hid
  rw [hid]
  have hInner (x : ℝ) :
      (∫ y, A.indicator (fun p => w p.1) (x,y) ∂(μ.map Y)) =
        w x * (μ {ω | Y ω ∈ Set.Icc (z-|x|) (z+|x|)}).toReal := by
    change (∫ y, {y | |y-z| ≤ |x|}.indicator (fun _ => w x) y ∂(μ.map Y)) = _
    rw [integral_indicator_abs_sub_le, Measure.map_apply hY measurableSet_Icc]
    exact mul_comm _ _
  simp_rw [hInner]
  calc
    _ ≤ ∫ x, (2*c)*(w x * |x|)+d*w x ∂(μ.map X) := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun x => mul_nonneg (hw0 _) ENNReal.toReal_nonneg
      · exact (hMapProd.const_mul _).add (hMapWeight.const_mul _)
      · exact Filter.Eventually.of_forall fun x => by
          have h := mul_le_mul_of_nonneg_left
            (hBound (z-|x|) (z+|x|) (by linarith [abs_nonneg x])) (hw0 x)
          calc
            _ ≤ w x * (c * (z+|x|-(z-|x|))+d) := h
            _ = _ := by ring
    _ = _ := by
      rw [integral_add (hMapProd.const_mul _) (hMapWeight.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_map hX.aemeasurable (hw.mul continuous_abs.measurable).aestronglyMeasurable,
        integral_map hX.aemeasurable hw.aestronglyMeasurable]

/-- A deterministic interval probability bound `c * L + d` for `Y`
implies the bound `2 * c * E|X| + d` for its independent random window
of radius `|X|`. [CGS11, §2.3.1] -/
lemma independent_random_window_probability_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ)
    (hInt : Integrable X μ) {c d : ℝ}
    (hBound : ∀ a b : ℝ, a ≤ b →
      (μ {ω | Y ω ∈ Set.Icc a b}).toReal ≤ c * (b-a) + d)
    (z : ℝ) :
    (μ {ω | |Y ω-z| ≤ |X ω|}).toReal ≤
      2*c*(∫ ω, |X ω| ∂μ)+d := by
  have h := independent_random_window_integral_le μ hX hY hInd (fun _ => 1)
    measurable_const (fun _ => zero_le_one) (integrable_const 1)
    (by simpa only [one_mul] using hInt.abs) hBound z
  have hE : MeasurableSet {ω | |Y ω-z| ≤ |X ω|} := measurableSet_le
    (continuous_abs.measurable.comp (hY.sub_const z)) (continuous_abs.measurable.comp hX)
  simpa [integral_indicator_const (1 : ℝ) hE, measureReal_def] using h

/-- The square-weighted probability of the independent random window
`|Y - z| ≤ |X|` is at most `2 * c * E|X|³ + d * EX²` when `Y`
has deterministic interval bounds `c * L + d`. [CGS11, §2.3.1] -/
lemma independent_random_window_sq_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ)
    (hX2 : Integrable (fun ω => X ω ^ 2) μ)
    (hX3 : Integrable (fun ω => |X ω| ^ 3) μ) {c d : ℝ}
    (hBound : ∀ a b : ℝ, a ≤ b →
      (μ {ω | Y ω ∈ Set.Icc a b}).toReal ≤ c * (b-a) + d)
    (z : ℝ) :
    (∫ ω, {ω | |Y ω-z| ≤ |X ω|}.indicator (fun ω => X ω ^ 2) ω ∂μ) ≤
      2*c*(∫ ω, |X ω| ^ 3 ∂μ)+d*(∫ ω, X ω ^ 2 ∂μ) := by
  have he (x : ℝ) : x ^ 2 * |x| = |x| ^ 3 := by rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ (a := |x|), sq_abs]
  simpa only [he] using independent_random_window_integral_le μ hX hY hInd (fun x => x ^ 2)
    (measurable_id.pow_const 2) sq_nonneg hX2
    (by simpa only [he] using hX3) hBound z
end BooleanAnalysis.ThresholdFunctions

