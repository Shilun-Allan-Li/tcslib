/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceExamples.Softmax

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Halfspace-count bound for smooth Gaussian polytope indicators

## Main definitions

The weighted score of the soft indicator is bounded by a logarithmic
exponential envelope.

## Main results

Gaussian exponential moments bound the expected Euclidean gradient
by `√(2 log (m + 1))` for `m` unit-normal constraints.

## References

* [Naz03] F. Nazarov, On the maximal perimeter of a convex set in Rn with respect
  to a Gaussian measure, Geometric Aspects of Functional Analysis (2003), 169–187.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BooleanAnalysis.GaussianSpace

open ThresholdFunctions

namespace PolytopeSoftmax

variable {ι : Type*} {n : ℕ} [Fintype ι]
variable (a : ι → Fin n → ℝ) (t : ι → ℝ) (β d : ℝ)
variable (ha : ∀ j, ∑ i, a j i ^ 2 = 1)
local notation "γ" => (Measure.pi fun _ : Fin n => standardGaussianMeasure)

omit [Fintype ι] in
include ha in
private lemma expProjection_integrable (r : ℝ) (j : ι) :
    Integrable (fun x => Real.exp (r * linearForm a j x)) γ := by
  have he : Integrable (fun u : ℝ => Real.exp (r * u)) standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    change r ∈ integrableExpSet id (gaussianReal 0 1)
    rw [integrableExpSet_id_gaussianReal]
    exact Set.mem_univ r
  simpa only [Function.comp_apply, linearForm_eq] using
    (measurePreserving_gaussianProjection (a j) (ha j)).integrable_comp_of_integrable he

omit [Fintype ι] in
include ha in
private lemma expProjection_integral (r : ℝ) (j : ι) :
    (∫ x, Real.exp (r * linearForm a j x) ∂γ) = Real.exp (r^2/2) := by
  have h := (measurePreserving_gaussianProjection (a j) (ha j)).map_eq
  simp only [← linearForm_eq] at h
  rw [standardGaussianMeasure_eq] at h
  calc
    _ = mgf (linearForm a j) γ r := rfl
    _ = _ := by simpa using mgf_gaussianReal h r

private noncomputable def expEnvelope (r : ℝ) (x : Fin n → ℝ) : ℝ :=
  1 + ∑ j, Real.exp (r * linearForm a j x)

private lemma expEnvelope_pos (r : ℝ) (x : Fin n → ℝ) : 0 < expEnvelope a r x := by
  refine add_pos_of_pos_of_nonneg zero_lt_one ?_
  exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

private lemma dot_le_log_envelope {r : ℝ} (hr : 0 < r) (x : Fin n → ℝ) :
    meanForm a t β d x x ≤ Real.log (expEnvelope a r x) / r := by
  have hnonneg : 0 ≤ Real.log (expEnvelope a r x) / r := by
    apply div_nonneg (Real.log_nonneg ?_) hr.le
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  rw [meanForm_eq]
  calc
    _ ≤ ∑ j, weight a t β d j x * (Real.log (expEnvelope a r x) / r) := by
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_
          (weight_nonneg a t β d j x)
      apply (le_div_iff₀ hr).2
      rw [mul_comm, ← Real.log_exp (r * linearForm a j x)]
      apply Real.log_le_log (Real.exp_pos _)
      exact (Finset.single_le_sum
        (f := fun j => Real.exp (r * (linearForm a j) x))
        (fun _ _ => (Real.exp_pos _).le) hj).trans (le_add_of_nonneg_left zero_le_one)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← sub_sub_cancel (1 : ℝ) (∑ j, weight a t β d j x)]
      rw [← inside_eq_sub_sum_weights]
      exact mul_le_of_le_one_left hnonneg (sub_le_self _ (inside_mem_Icc a t β d x).1)

include ha in
private lemma integral_dot_le {r : ℝ} (hr : 0 < r) :
    (∫ x, meanForm a t β d x x ∂γ) ≤
      (Real.log ((Fintype.card ι : ℝ) + 1) + r^2/2) / r := by
  letI : IsProbabilityMeasure standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    infer_instance
  let c : ℝ := ((Fintype.card ι : ℝ) + 1) * Real.exp (r^2/2)
  have hc : 0 < c := by dsimp [c]; positivity
  have henv : Integrable (expEnvelope a r) γ := by
    exact (integrable_const 1).add
      (integrable_finset_sum _ fun j _ => expProjection_integrable a ha r j)
  have henv' : (∫ x, expEnvelope a r x ∂γ) ≤ c := by
    calc
      _ = 1 + (Fintype.card ι : ℝ) * Real.exp (r^2/2) := by
        simp only [expEnvelope]
        rw [integral_add (integrable_const _)
          (integrable_finset_sum _ fun j _ => expProjection_integrable a ha r j),
          integral_finset_sum _ (fun j _ => expProjection_integrable a ha r j)]
        simp [expProjection_integral a ha]
      _ ≤ _ := by
        dsimp [c]
        rw [add_mul, one_mul]
        have : 1 ≤ Real.exp (r^2/2) := Real.one_le_exp (by positivity)
        linarith
  have hmajor : Integrable (fun x => (Real.log c + (expEnvelope a r x / c - 1)) / r) γ :=
    ((integrable_const _).add ((henv.div_const _).sub (integrable_const _))).div_const _
  calc
    _ ≤ ∫ x, (Real.log c + (expEnvelope a r x / c - 1)) / r ∂γ := by
      refine integral_mono (integrable_meanForm_dot a t β d ha) hmajor fun x =>
        (dot_le_log_envelope a t β d hr x).trans ?_
      apply div_le_div_of_nonneg_right _ hr.le
      have h := Real.log_le_sub_one_of_pos (div_pos (expEnvelope_pos a r x) hc)
      rw [Real.log_div (expEnvelope_pos a r x).ne' hc.ne'] at h
      linarith
    _ ≤ Real.log c / r := by
      have hsub : Integrable (fun x => expEnvelope a r x / c - 1) γ :=
        (henv.div_const _).sub (integrable_const _)
      rw [integral_div, integral_add (integrable_const _) hsub,
        integral_sub (f := fun x => expEnvelope a r x / c) (g := fun _ => 1)
          (henv.div_const _) (integrable_const _), integral_div]
      simp only [integral_const, measureReal_univ_eq_one, one_smul]
      apply div_le_div_of_nonneg_right _ hr.le
      have h : (∫ x, expEnvelope a r x ∂γ) / c ≤ 1 :=
        (div_le_iff₀ hc).2 (by simpa using henv')
      linarith
    _ = _ := by
      dsimp [c]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]

include ha in
/-- The expected Euclidean gradient of a soft polytope indicator is at most
`√(2 log (m + 1))` for `m` unit-normal constraints. [Naz03]

**Proof sketch.** The gradient norm is bounded by the divergence of the soft
weighted normal. Gaussian integration by parts turns its expected divergence
into the expected inner product with the input. Bound that inner product by a
logarithmic exponential envelope, and use the Gaussian exponential moment at
the optimizing scale. -/
lemma lintegral_gradient_le (hβ : 0 ≤ β) :
    (∫⁻ x, ENNReal.ofReal
      (Real.sqrt (∑ i, (differential a t β d x (Pi.single i 1)) ^ 2)) ∂γ) ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.log ((Fintype.card ι : ℝ) + 1))) := by
  by_cases h : Nonempty ι
  · let r := Real.sqrt (2 * Real.log ((Fintype.card ι : ℝ) + 1))
    have hr : 0 < r := by
      have hcard := Fintype.card_pos_iff.mpr h
      exact Real.sqrt_pos.2 (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (by omega :
        1 < Fintype.card ι + 1))))
    have hrsq : r^2 = 2 * Real.log ((Fintype.card ι : ℝ) + 1) :=
      Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg (by
        exact le_add_of_nonneg_left (Nat.cast_nonneg _))))
    calc
      _ ≤ ENNReal.ofReal (∫ x, meanForm a t β d x x ∂γ) :=
        lintegral_gradient_le_integral_dot a t β d ha hβ
      _ ≤ ENNReal.ofReal r := by
        apply ENNReal.ofReal_le_ofReal
        refine (integral_dot_le a t β d ha hr).trans_eq ?_
        apply (div_eq_iff hr.ne').2
        nlinarith [hrsq]
  · letI : IsEmpty ι := not_nonempty_iff.mp h
    simp [differential_eq]

end PolytopeSoftmax
end BooleanAnalysis.GaussianSpace
