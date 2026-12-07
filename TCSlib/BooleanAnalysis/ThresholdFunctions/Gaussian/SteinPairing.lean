/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.IndependentSums
open MeasureTheory ProbabilityTheory
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
/-!
# Stein pairing identities for independent sums

## Main definitions

This file introduces no definitions.

## Main results

* `indepFun_sum_sub`: each independent coordinate is independent of the remaining sum.
* `integral_stein_residual_eq_sum`: a Stein pairing separates into slope
  increments and coordinate-weighted Taylor defects.

The identity is generic in the bounded test function and bounded slope.
It serves both half-line and absolute-value normal approximation.

## References

* [CGS11] Louis H. Y. Chen, Larry Goldstein, and Qi-Man Shao,
  *Normal Approximation by Stein's Method*, Springer, 2011, Chapter 2, §2.3.1.
-/

namespace BooleanAnalysis.ThresholdFunctions
/-- A coordinate of an independent family is independent of the sum with that
coordinate removed. [CGS11, §2.3.1]

**Proof sketch.** Express the remaining sum over the erased finite set
and apply independence of disjoint subfamilies. -/
lemma indepFun_sum_sub {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X μ) (i : ι) :
    IndepFun (X i) (fun ω ↦ (∑ j, X j ω) - X i ω) μ := by
  classical
  have hind := (hInd.indepFun_finset_sum_of_notMem hX
    (Finset.notMem_erase i Finset.univ)).symm
  have he : (fun ω ↦ (∑ j, X j ω) - X i ω) =
      (fun ω ↦ ∑ j ∈ Finset.univ.erase i, X j ω) := by
    funext ω
    have h := Finset.sum_erase_add (s := Finset.univ) (a := i)
      (f := fun j ↦ X j ω) (Finset.mem_univ i)
    linarith
  rw [he]
  convert hind using 1
  funext ω
  simp



/-- For a centered independent sum of second moment one, the expected
pairing `g(W) - W r(W)` equals the sum of variance-weighted increments
of `g` minus coordinate-weighted first-order defects of `r`.
The test function and slope are measurable and bounded; no derivative
hypothesis is needed for this algebraic identity. [CGS11, §2.3.1]

**Proof sketch.** Use the leave-one-out identity for the pairing with the
sum. Independence factors each coordinate square against the slope at the
remaining sum. The total second moment one supplies the full slope
coefficient. Expand and regroup the finite sum. -/
lemma integral_stein_residual_eq_sum {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hX2 : ∀ i, MemLp (X i) 2 μ) (hInd : iIndepFun X μ)
    (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hsecond : (∑ i, ∫ ω, X i ω ^ 2 ∂μ) = 1)
    (r g : ℝ → ℝ) (hr : Measurable r) (hg : Measurable g)
    (C D : ℝ) (hrb : ∀ x, |r x| ≤ C) (hgb : ∀ x, |g x| ≤ D) :
    let W : Ω → ℝ := fun ω ↦ ∑ i, X i ω
    let Y : ι → Ω → ℝ := fun i ω ↦ W ω - X i ω
    (∫ ω, g (W ω) - W ω * r (W ω) ∂μ) =
      ∑ i, ((∫ ω, X i ω ^ 2 ∂μ) *
        (∫ ω, g (W ω) - g (Y i ω) ∂μ) -
        ∫ ω, X i ω * (r (W ω) - r (Y i ω) -
          X i ω * g (Y i ω)) ∂μ) := by
  classical
  let W : Ω → ℝ := fun ω ↦ ∑ i, X i ω
  let Y : ι → Ω → ℝ := fun i ω ↦ W ω - X i ω
  have hW : Measurable W := Finset.measurable_sum _ (fun i _ ↦ hX i)
  have hW2 : MemLp W 2 μ := memLp_finset_sum _ (fun i _ ↦ hX2 i)
  have hY (i : ι) : Measurable (Y i) := hW.sub (hX i)
  have hmem {Z : Ω → ℝ} (hZ : Measurable Z) (f : ℝ → ℝ) (hf : Measurable f)
      (B : ℝ) (hb : ∀ x, |f x| ≤ B) : MemLp (fun ω => f (Z ω)) 2 μ := by
    apply MemLp.of_bound (hf.comp hZ).aestronglyMeasurable B
    exact Filter.Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hb (Z ω)
  have hsW := (hmem hW g hg D hgb).integrable (by norm_num)
  have hsY (i : ι) := (hmem (hY i) g hg D hgb).integrable (by norm_num)
  have hD (i : ι) : Integrable (fun ω ↦ X i ω *
      (r (W ω) - r (Y i ω))) μ :=
    (hX2 i).integrable_mul ((hmem hW r hr C hrb).sub
      (hmem (hY i) r hr C hrb))
  have hQ (i : ι) : Integrable (fun ω ↦ X i ω ^ 2 *
      g (Y i ω)) μ := by
    simpa only [mul_comm] using (hX2 i).integrable_sq.bdd_mul
      (hg.comp (hY i)).aestronglyMeasurable
      ⟨D, fun ω ↦ by simpa only [Real.norm_eq_abs] using hgb (Y i ω)⟩
  have hfactor (i : ι) : (∫ ω, X i ω ^ 2 * g (Y i ω) ∂μ) =
      (∫ ω, X i ω ^ 2 ∂μ) * (∫ ω, g (Y i ω) ∂μ) := by
    exact ((indepFun_sum_sub μ X hX hInd i).comp
      (measurable_id.pow_const 2) hg).integral_fun_mul_eq_mul_integral
      (hX i |>.pow_const 2).aestronglyMeasurable
      (hg.comp (hY i)).aestronglyMeasurable
  have hterm (i : ι) :
      (∫ ω, X i ω * (r (W ω) - r (Y i ω) -
        X i ω * g (Y i ω)) ∂μ) =
      (∫ ω, X i ω * (r (W ω) - r (Y i ω)) ∂μ) -
        (∫ ω, X i ω ^ 2 ∂μ) * (∫ ω, g (Y i ω) ∂μ) := by
    have hp (ω : Ω) : X i ω * (r (W ω) - r (Y i ω) -
        X i ω * g (Y i ω)) =
      X i ω * (r (W ω) - r (Y i ω)) -
        X i ω ^ 2 * g (Y i ω) := by ring
    simp_rw [hp]
    rw [integral_sub (hD i) (hQ i), hfactor]
  have hpair := integral_sum_mul_eq_sum_leave_one_out μ X hInd hX
    (fun i ↦ (hX2 i).integrable (by norm_num)) hMean
    r hr C hrb
  change (∫ ω, g (W ω) - W ω * r (W ω) ∂μ) =
    ∑ i, ((∫ ω, X i ω ^ 2 ∂μ) *
      (∫ ω, g (W ω) - g (Y i ω) ∂μ) -
      ∫ ω, X i ω * (r (W ω) - r (Y i ω) -
        X i ω * g (Y i ω)) ∂μ)
  have hWr : Integrable (fun ω ↦ W ω * r (W ω)) μ :=
    hW2.integrable_mul (hmem hW r hr C hrb)
  rw [integral_sub hsW hWr]
  change (∫ ω, g (W ω) ∂μ) -
    (∫ ω, (∑ i, X i ω) * r (∑ i, X i ω) ∂μ) = _
  rw [hpair]
  simp_rw [integral_sub hsW (hsY _), hterm]
  have halg (i : ι) :
      (∫ ω, X i ω ^ 2 ∂μ) *
        ((∫ ω, g (W ω) ∂μ) -
          (∫ ω, g (Y i ω) ∂μ)) -
        ((∫ ω, X i ω * (r (W ω) - r (Y i ω)) ∂μ) -
          (∫ ω, X i ω ^ 2 ∂μ) * (∫ ω, g (Y i ω) ∂μ)) =
      (∫ ω, X i ω ^ 2 ∂μ) * (∫ ω, g (W ω) ∂μ) -
        (∫ ω, X i ω * (r (W ω) - r (Y i ω)) ∂μ) := by ring
  simp_rw [halg]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsecond, one_mul]



end BooleanAnalysis.ThresholdFunctions

