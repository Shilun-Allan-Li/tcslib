/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.BerryEsseen

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Berry–Esseen under finite third-moment hypotheses

## Main definitions

The existing Kolmogorov distance and standard Gaussian law are reused.

## Main results

* `kolmogorovDistance_sum_le_of_memLp`: classical Berry–Esseen for almost everywhere
  measurable inputs with finite third moments.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §5.2, Berry–Esseen theorem, and §11.5, Corollary 11.62.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace BooleanAnalysis.GaussianSpace.Invariance

open ThresholdFunctions

/-- The classical Berry–Esseen estimate holds with finite third moments and
almost everywhere measurability, without pointwise measurability assumptions.
[OD14, §5.2, Berry–Esseen theorem]

**Proof sketch.** Choose measurable representatives for all inputs. Almost
sure equality preserves independence, moments, and the distribution of their
sum. Apply the existing classical estimate to these representatives. -/
lemma kolmogorovDistance_sum_le_of_memLp {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hInd : iIndepFun X μ) (hX : ∀ i, MemLp (X i) 3 μ)
    (hMean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hsecond : (∑ i, ∫ ω, X i ω ^ 2 ∂μ) = 1) :
    kolmogorovDistance (μ.map fun ω => ∑ i, X i ω) standardGaussianMeasure ≤
      (140 + 2 * (2 + (standardGaussianPDF 0)⁻¹)) *
        ∑ i, ∫ ω, |X i ω| ^ 3 ∂μ :=
  (by
  classical
  let Y (i : ι) := (hX i).aestronglyMeasurable.mk (X i)
  have heq (i : ι) : X i =ᵐ[μ] Y i := (hX i).aestronglyMeasurable.ae_eq_mk
  have hYm (i : ι) : Measurable (Y i) :=
    (hX i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hi (i : ι) (f : ℝ → ℝ) :
      (∫ ω, f (X i ω) ∂μ) = ∫ ω, f (Y i ω) ∂μ :=
    integral_congr_ae ((heq i).fun_comp f)
  have hY3 (i : ι) : Integrable (fun ω => |Y i ω| ^ 3) μ := by
    simpa only [Real.norm_eq_abs] using (hX i).integrable_norm_pow'.congr
      (by filter_upwards [heq i] with ω hω; rw [hω, Real.norm_eq_abs])
  have hYs : (∑ i, ∫ ω, Y i ω ^ 2 ∂μ) = 1 := by
    rw [← hsecond]
    exact Finset.sum_congr rfl (fun i _ => (hi i (fun t => t ^ 2)).symm)
  have hsums : (fun ω => ∑ i, X i ω) =ᵐ[μ] (fun ω => ∑ i, Y i ω) := by
    filter_upwards [ae_all_iff.mpr heq] with ω hω
    exact Finset.sum_congr rfl (fun i _ => hω i)
  rw [Measure.map_congr hsums]
  have h := kolmogorovDistance_sum_le μ Y (iIndepFun.congr heq hInd) hYm hY3
    (fun i => (hi i id).symm.trans (hMean i)) hYs
  have hbudget : (∑ i, ∫ ω, |Y i ω| ^ 3 ∂μ) = ∑ i, ∫ ω, |X i ω| ^ 3 ∂μ :=
    Finset.sum_congr rfl (fun i _ => (hi i (fun t => |t| ^ 3)).symm)
  simpa only [hbudget] using h
)

end BooleanAnalysis.GaussianSpace.Invariance
