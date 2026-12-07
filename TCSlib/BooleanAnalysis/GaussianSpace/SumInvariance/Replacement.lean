/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.GaussianSpace.Invariance.Sequence

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Coordinate replacement for sums

## Main definitions

The independent input families and hybrid sequence from `Invariance.Sequence` are reused.

## Main results

* `Invariance.single_coordinate_sum_replacement_c3`: third-order comparison when just
  one summand changes.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.5, Invariance Principle for Sums.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace BooleanAnalysis.GaussianSpace.Invariance

/-- Replacing one summand by an independent input with matching first two moments
costs at most `C/6` times the two third absolute moments.
[OD14, §11.5, Invariance Principle for Sums]

**Proof sketch.** Sum the unchanged coordinates to obtain a common background,
independent of either replaced input. Apply the affine third-order replacement
bound with coefficient one. Finite third moments ensure integrability of the tests. -/
theorem single_coordinate_sum_replacement_c3
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (i : Fin n) (X Y : Fin n → Ω → ℝ)
    (hIX : iIndepFun X μ) (hIY : iIndepFun Y μ)
    (hX : ∀ j, MemLp (X j) 3 μ) (hY : ∀ j, MemLp (Y j) 3 μ)
    (hXY : ∀ j, j ≠ i → X j = Y j)
    (hm : (∫ ω, X i ω ∂μ) = ∫ ω, Y i ω ∂μ)
    (hs : (∫ ω, X i ω ^ 2 ∂μ) = ∫ ω, Y i ω ^ 2 ∂μ)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 3 ψ)
    (C : ℝ) (hC : ∀ t, |iteratedDeriv 3 ψ t| ≤ C) :
    |(∫ ω, ψ (∑ j, X j ω) ∂μ) - (∫ ω, ψ (∑ j, Y j ω) ∂μ)| ≤
      (C / 6) * ((∫ ω, |X i ω| ^ 3 ∂μ) + ∫ ω, |Y i ω| ^ 3 ∂μ) :=
  (by
  classical
  let A : Ω → ℝ := fun ω => ∑ j ∈ Finset.univ.erase i, X j ω
  have hAeq : A = fun ω => ∑ j ∈ Finset.univ.erase i, Y j ω := by
    funext ω
    apply Finset.sum_congr rfl
    intro j hj
    rw [hXY j (Finset.mem_erase.mp hj).1]
  have hsplitX (ω : Ω) : A ω + 1 * X i ω = ∑ j, X j ω := by
    simpa only [A, one_mul] using
      Finset.sum_erase_add Finset.univ (fun j => X j ω) (Finset.mem_univ i)
  have hsplitY (ω : Ω) : A ω + 1 * Y i ω = ∑ j, Y j ω := by
    rw [hAeq]
    simpa only [one_mul] using
      Finset.sum_erase_add Finset.univ (fun j => Y j ω) (Finset.mem_univ i)
  have hind (Z : Fin n → Ω → ℝ) (hIZ : iIndepFun Z μ)
      (hZ : ∀ j, MemLp (Z j) 3 μ) :
      IndepFun (Z i) (fun ω => ((∑ j ∈ Finset.univ.erase i, Z j ω), (1 : ℝ))) μ := by
    have h := (hIZ.indepFun_finset_sum_of_notMem₀
      (fun j => (hZ j).aemeasurable) (Finset.notMem_erase i Finset.univ)).symm
    convert h.comp measurable_id
      (show Measurable (fun x : ℝ => (x, (1 : ℝ))) by fun_prop) using 1
    ext ω
    simp only [Function.comp_apply, Finset.sum_apply]
    rfl
  have hA : MemLp A 3 μ := memLp_finset_sum _ (fun j _ => hX j)
  have hU := integrable_test_of_memLp 2
    (memLp_finset_sum Finset.univ (fun j _ => hX j)) ψ hψ C hC
  have hV := integrable_test_of_memLp 2
    (memLp_finset_sum Finset.univ (fun j _ => hY j)) ψ hψ C hC
  have hiY : IndepFun (Y i) (fun ω => (A ω, (1 : ℝ))) μ := by
    rw [hAeq]
    exact hind Y hIY hY
  have h := independent_affine_replacement_bound_c3 A (fun _ => 1) (X i) (Y i)
    (hA.aemeasurable.prodMk aemeasurable_const)
    (memLp_const 1) (hX i) (hY i) hm hs (hind X hIX hX) hiY ψ hψ C hC
    (by simpa only [hsplitX] using hU) (by simpa only [hsplitY] using hV)
  simp only [hsplitX, hsplitY] at h
  simpa using h
)

/-- A hybrid coordinate uses the right copy before the replacement index and the
left copy at and after it. This supplies the defining equation for the reused sequence. -/
lemma hybridInput_apply {n : ℕ} {Ω : Type*}
    (Z : (Fin n ⊕ Fin n) → Ω → ℝ) (r : ℕ) (i : Fin n) :
    hybridInput Z r i = if i.val < r then Z (Sum.inr i) else Z (Sum.inl i) := by
  change Z (if i.val < r then Sum.inr i else Sum.inl i) = _
  split_ifs <;> rfl

/-- Mutually independent copies with matching first two moments satisfy the
third-order sum comparison. [OD14, §11.5, Invariance Principle for Sums]

**Proof sketch.** Replace the summands in index order. Each hybrid is independent
and consecutive hybrids agree off the replaced index. Apply the one-coordinate
bound and sum the errors by the triangle inequality. -/
theorem sum_invariance_of_independent_pair
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : (Fin n ⊕ Fin n) → Ω → ℝ) (hIZ : iIndepFun Z μ)
    (hZ : ∀ j, MemLp (Z j) 3 μ)
    (hm : ∀ i, (∫ ω, Z (Sum.inl i) ω ∂μ) = ∫ ω, Z (Sum.inr i) ω ∂μ)
    (hs : ∀ i, (∫ ω, Z (Sum.inl i) ω ^ 2 ∂μ) = ∫ ω, Z (Sum.inr i) ω ^ 2 ∂μ)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 3 ψ)
    (C : ℝ) (hC : ∀ t, |iteratedDeriv 3 ψ t| ≤ C) :
    |(∫ ω, ψ (∑ i, Z (Sum.inl i) ω) ∂μ) -
      (∫ ω, ψ (∑ i, Z (Sum.inr i) ω) ∂μ)| ≤
      (C / 6) * ((∑ i, ∫ ω, |Z (Sum.inl i) ω| ^ 3 ∂μ) +
        ∑ i, ∫ ω, |Z (Sum.inr i) ω| ^ 3 ∂μ) :=
  (by
  classical
  let P : ℕ → ℝ := fun r => ∫ ω, ψ (∑ i, hybridInput Z r i ω) ∂μ
  have hI (r : ℕ) : iIndepFun (hybridInput Z r) μ :=
    iIndepFun.precomp (f := Z) (g := hybridIndex r) (hybridIndex_injective r) hIZ
  have hstep (i : Fin n) :
      |P i.val - P (i.val + 1)| ≤
        (C / 6) * ((∫ ω, |Z (Sum.inl i) ω| ^ 3 ∂μ) +
          ∫ ω, |Z (Sum.inr i) ω| ^ 3 ∂μ) := by
    have hleft : hybridInput Z i.val i = Z (Sum.inl i) := by
      rw [hybridInput_apply, if_neg (lt_irrefl _)]
    have hright : hybridInput Z (i.val + 1) i = Z (Sum.inr i) := by
      rw [hybridInput_apply, if_pos (Nat.lt_succ_self _)]
    have h := single_coordinate_sum_replacement_c3 i
      (hybridInput Z i.val) (hybridInput Z (i.val + 1))
      (hI i.val) (hI (i.val + 1))
      (fun j => hZ (hybridIndex i.val j)) (fun j => hZ (hybridIndex (i.val + 1) j))
      (fun j hji => hybridInput_succ_off Z i j hji)
      (by rw [hleft, hright]; exact hm i)
      (by rw [hleft, hright]; exact hs i) ψ hψ C hC
    simpa only [hleft, hright] using h
  calc
    _ = dist (P 0) (P n) := by
      simp only [P, hybridInput_zero, hybridInput_all, Real.dist_eq]
    _ ≤ ∑ r ∈ Finset.range n, dist (P r) (P (r + 1)) := dist_le_range_sum_dist P n
    _ = ∑ i : Fin n, dist (P i.val) (P (i.val + 1)) :=
      (Fin.sum_univ_eq_sum_range (fun r => dist (P r) (P (r + 1))) n).symm
    _ ≤ ∑ i : Fin n, (C / 6) * ((∫ ω, |Z (Sum.inl i) ω| ^ 3 ∂μ) +
          ∫ ω, |Z (Sum.inr i) ω| ^ 3 ∂μ) :=
      Finset.sum_le_sum fun i _ => by simpa only [Real.dist_eq] using hstep i
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
)

end BooleanAnalysis.GaussianSpace.Invariance
