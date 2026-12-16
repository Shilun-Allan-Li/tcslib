/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.GaussianTail
import Mathlib.Probability.Distributions.Uniform

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# A finite-bit approximation to one Gaussian coordinate

## Main definitions

The internal bin index splits the Gaussian law into equiprobable intervals.

## Main results

A fixed block of independent bits suffices to sample a rational approximation
to a standard Gaussian with arbitrarily small mean square error.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §11.7, (11.34). We make the sampling precision explicit.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace BooleanAnalysis.GaussianSpace.MaxCut

open ThresholdFunctions

local instance : IsProbabilityMeasure standardGaussianMeasure := by
  rw [standardGaussianMeasure_eq]
  infer_instance

/-- The CDF of a Gaussian sample is uniform on the unit interval.
**Proof sketch.** Invert the strictly increasing CDF in the interior.
The endpoint events are empty and universal respectively. -/
private lemma cdf_mass {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    standardGaussianMeasure.real {x | standardGaussianCDF x < p} = p := by
  rcases hp.1.eq_or_lt with h | h
  · subst p
    simp [show {x | standardGaussianCDF x < 0} = ∅ from
      Set.eq_empty_of_forall_notMem fun x => (standardGaussianCDF_pos x).not_gt]
  rcases hp.2.eq_or_lt with h' | h'
  · subst p
    simp [standardGaussianCDF_lt_one]
  obtain ⟨t, rfl⟩ := exists_standardGaussianCDF_eq h h'
  haveI : NoAtoms standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    exact noAtoms_gaussianReal (by norm_num)
  simp only [standardGaussianCDF_strictMono.lt_iff_lt]
  change standardGaussianMeasure.real (Set.Iio t) = _
  rw [measureReal_congr Iio_ae_eq_Iic, standardGaussianCDF_eq]
  rfl

private noncomputable def bin (k : ℕ) (x : ℝ) : Fin (2 ^ k) :=
  ⟨⌊standardGaussianCDF x * (2 : ℝ) ^ k⌋₊, by
    rw [Nat.floor_lt (by have := standardGaussianCDF_pos x; positivity)]
    push_cast
    exact mul_lt_of_lt_one_left (by positivity) (standardGaussianCDF_lt_one x)⟩

private lemma bin_measurable (k : ℕ) : Measurable (bin k) := by
  apply Monotone.measurable
  intro x y h
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right
    (standardGaussianCDF_strictMono.monotone h) (by positivity))

private lemma bin_eq (k : ℕ) (x : ℝ) (j : Fin (2 ^ k)) :
    bin k x = j ↔ (j.val : ℝ) / 2 ^ k ≤ standardGaussianCDF x ∧
      standardGaussianCDF x < (j.val + 1 : ℝ) / 2 ^ k := by
  rw [Fin.ext_iff, div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  exact Nat.floor_eq_iff (by have := standardGaussianCDF_pos x; positivity)

/-- Each bin has mass exactly 2⁻ᵏ, including the two unbounded tail bins.
**Proof sketch.** Write its preimage as a difference of nested CDF sublevel sets. -/
private lemma bin_uniform (k : ℕ) :
    MeasurePreserving (bin k) standardGaussianMeasure
      (PMF.uniformOfFintype (Fin (2 ^ k))).toMeasure := by
  refine ⟨bin_measurable k, Measure.ext_of_singleton fun j => ?_⟩
  rw [Measure.map_apply (bin_measurable k) (measurableSet_singleton j),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j), PMF.uniformOfFintype_apply]
  let a := (j.val : ℝ) / 2 ^ k
  let b := (j.val + 1 : ℝ) / 2 ^ k
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hb : b ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    rw [one_mul]
    exact_mod_cast j.isLt
  have heq : bin k ⁻¹' {j} =
      {x | standardGaussianCDF x < b} \ {x | standardGaussianCDF x < a} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, bin_eq, Set.mem_diff,
      Set.mem_setOf_eq, not_lt, and_comm, a, b]
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp) |>.mp
  rw [heq, ← measureReal_def, measureReal_diff (s₁ := {x | standardGaussianCDF x < b})
    (s₂ := {x | standardGaussianCDF x < a}) (fun x hx => lt_of_lt_of_le hx hab)
    (measurableSet_lt continuous_standardGaussianCDF.measurable measurable_const),
    cdf_mass ⟨ha.trans hab, hb⟩, cdf_mass ⟨ha, hab.trans hb⟩]
  simp [a, b, add_div, one_div]


/-- Pick a rational representative near the smallest absolute value in each
bin. The extra unit of slack gives a common square-integrable envelope.
**Proof sketch.** Approach the infimum within one half. The right endpoint
is excluded, so a nearby rational to the right stays in the same bin. -/
private lemma exists_table_entry (k : ℕ) (j : Fin (2 ^ k)) :
    ∃ q : ℚ, ∀ x : ℝ, bin k x = j → bin k q = j ∧ |(q : ℝ)| ≤ |x| + 1 := by
  let S := {r : ℝ | ∃ x, bin k x = j ∧ |x| = r}
  by_cases h : S.Nonempty
  · obtain ⟨_, ⟨x, hx, rfl⟩, hsmall⟩ := exists_lt_of_csInf_lt h
      (show sInf S < sInf S + 1 / 2 by linarith)
    obtain ⟨hl, hu⟩ := (bin_eq k x j).mp hx
    have hnear := continuous_standardGaussianCDF.continuousAt.eventually
      (gt_mem_nhds hu)
    obtain ⟨y, hy, hxy⟩ := ((hnear.and (gt_mem_nhds
      (show x < x + 1 / 2 by linarith))).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi x)) |>.and self_mem_nhdsWithin).exists
    obtain ⟨q, hq, hqy⟩ := exists_rat_btwn (show x < y from hxy)
    refine ⟨q, fun z hz => ⟨(bin_eq _ _ _).mpr
      ⟨hl.trans (standardGaussianCDF_strictMono hq).le,
       (standardGaussianCDF_strictMono hqy).trans hy.1⟩, ?_⟩⟩
    have hmin : sInf S ≤ |z| := csInf_le
      ⟨0, fun _ ⟨w, _, hw⟩ => hw ▸ abs_nonneg w⟩ ⟨z, hz, rfl⟩
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (le_refl |x|), hy.2]
  · exact ⟨0, fun x hx => (h ⟨|x|, x, hx, rfl⟩).elim⟩

private noncomputable def entry (k : ℕ) (j : Fin (2 ^ k)) : ℚ :=
  (exists_table_entry k j).choose

private lemma entry_spec (k : ℕ) (x : ℝ) :
    bin k (entry k (bin k x)) = bin k x ∧ |(entry k (bin k x) : ℝ)| ≤ |x| + 1 :=
  (exists_table_entry k (bin k x)).choose_spec x rfl


/-- Two samples in the same bin differ by at most one bin width on the CDF scale. -/
private lemma cdf_gap {k : ℕ} {x y : ℝ} (h : bin k x = bin k y) :
    standardGaussianCDF x - standardGaussianCDF y < (2⁻¹ : ℝ) ^ k := by
  have hu := ((bin_eq k x _).mp h).2
  have hl := ((bin_eq k y _).mp rfl).1
  rw [add_div, one_div, ← inv_pow] at hu
  linarith

/-- The rational representatives converge pointwise to the original sample.
**Proof sketch.** Strict increase of the CDF separates any two distinct
points, whereas the CDF gap inside a bin tends to zero. -/
private lemma entry_tendsto (x : ℝ) :
    Tendsto (fun k => (entry k (bin k x) : ℝ)) atTop (𝓝 x) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [h.eventually (gt_mem_nhds (sub_pos.mpr
      (standardGaussianCDF_strictMono ha)))] with k hk
    apply standardGaussianCDF_strictMono.lt_iff_lt.mp
    linarith [cdf_gap (entry_spec k x).1.symm]
  · intro b hb
    filter_upwards [h.eventually (gt_mem_nhds (sub_pos.mpr
      (standardGaussianCDF_strictMono hb)))] with k hk
    apply standardGaussianCDF_strictMono.lt_iff_lt.mp
    linarith [cdf_gap (entry_spec k x).1]

/-- The coupled mean square error tends to zero.
**Proof sketch.** The squared error is bounded by 8x² + 2 uniformly in the
precision. Apply dominated convergence using the Gaussian second moment. -/
private lemma entry_error_tendsto :
    Tendsto (fun k => ∫ x, ((entry k (bin k x) : ℝ) - x) ^ 2 ∂standardGaussianMeasure)
      atTop (𝓝 0) := by
  have hsq : Integrable (fun x : ℝ => x ^ 2) standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    exact (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  rw [← integral_zero ℝ ℝ (μ := standardGaussianMeasure)]
  apply tendsto_integral_of_dominated_convergence (fun x => 8 * x ^ 2 + 2)
  · intro k
    have hm := (measurable_of_countable fun j => (entry k j : ℝ)).comp (bin_measurable k)
    exact ((hm.sub measurable_id).pow_const 2).aestronglyMeasurable
  · exact (hsq.const_mul 8).add (integrable_const 2)
  · intro k
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have ht := (abs_sub _ _).trans (add_le_add (entry_spec k x).2 (le_refl |x|))
    have hpow := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hpow
    nlinarith [sq_abs x,
      sq_nonneg (2 * |x| - 1)]
  · filter_upwards with x
    simpa using ((entry_tendsto x).sub (tendsto_const_nhds (x := x))).pow 2

/-- A rational table sampled by a uniform index has rational mean. -/
private lemma table_mean (k : ℕ) (q : Fin (2 ^ k) → ℚ) :
    ∃ m : ℚ, (∫ x, (q (bin k x) : ℝ) ∂standardGaussianMeasure) = m := by
  refine ⟨∑ j, ((2 : ℚ) ^ k)⁻¹ * q j, ?_⟩
  rw [← integral_map (bin_measurable k).aemeasurable
    (measurable_of_countable fun j => (q j : ℝ)).aestronglyMeasurable,
    (bin_uniform k).map_eq, integral_fintype _ Integrable.of_finite]
  simp [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]

/-- A finite lookup table has finite second moment under any input law of mass one. -/
private lemma table_memLp (k : ℕ) (q : Fin (2 ^ k) → ℚ) :
    MemLp (fun x => (q (bin k x) : ℝ)) 2 standardGaussianMeasure := by
  obtain ⟨C, hC⟩ := Finite.bddAbove_range (fun j => ‖(q j : ℝ)‖)
  exact MemLp.of_bound ((measurable_of_countable fun j => (q j : ℝ)).comp
    (bin_measurable k)).aestronglyMeasurable C
      (Eventually.of_forall fun x => hC ⟨bin k x, rfl⟩)

/-- For any positive mean square tolerance, a fixed rational table indexed
by a uniform k-bit word can be coupled to a standard Gaussian with centered
error below that tolerance. [OD14, §11.7, (11.34), finite-precision variant]
The table depends only on the tolerance. The coupling is for analysis and
is not needed to sample from the table.

**Proof sketch.** Choose sufficiently fine equal-mass bins using convergence
in mean square. Subtract the rational mean of the table from each entry.
This centers the error and replaces its second moment by its variance. -/
theorem exists_gaussian_table (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (q : Fin (2 ^ k) → ℚ) (b : ℝ → Fin (2 ^ k)),
      MeasurePreserving b standardGaussianMeasure
        (PMF.uniformOfFintype (Fin (2 ^ k))).toMeasure ∧
      MemLp (fun x => (q (b x) : ℝ) - x) 2 standardGaussianMeasure ∧
      (∫ x, (q (b x) : ℝ) - x ∂standardGaussianMeasure) = 0 ∧
      (∫ x, ((q (b x) : ℝ) - x) ^ 2 ∂standardGaussianMeasure) < ε := by
  obtain ⟨k, hk⟩ := (entry_error_tendsto.eventually (gt_mem_nhds hε)).exists
  obtain ⟨m, hm⟩ := table_mean k (entry k)
  let e := fun x => (entry k (bin k x) : ℝ) - x
  have hx : MemLp (fun x : ℝ => x) 2 standardGaussianMeasure := by
    rw [standardGaussianMeasure_eq]
    exact memLp_id_gaussianReal' 2 (by norm_num)
  have he : MemLp e 2 standardGaussianMeasure := (table_memLp k (entry k)).sub hx
  have hmean : (∫ x, e x ∂standardGaussianMeasure) = m := by
    dsimp only [e]
    rw [integral_sub ((table_memLp k (entry k)).integrable (by norm_num))
      (hx.integrable (by norm_num)), hm, standardGaussianMeasure_eq,
      integral_id_gaussianReal, sub_zero]
  refine ⟨k, fun j => entry k j - m, bin k, bin_uniform k, ?_⟩
  have heq : (fun x => ((entry k (bin k x) - m : ℚ) : ℝ) - x) =
      fun x => e x - (m : ℝ) := by
    ext x
    simp only [e, Rat.cast_sub]
    ring
  simp only [heq]
  refine ⟨he.sub (memLp_const _), ?_, ?_⟩
  · rw [integral_sub (he.integrable (by norm_num)) (integrable_const _), hmean]
    simp
  · have hv := variance_le_expectation_sq he.aestronglyMeasurable
    rw [variance_eq_integral he.aestronglyMeasurable.aemeasurable, hmean] at hv
    simp_rw [show ∀ x, ((entry k (bin k x) - m : ℚ) : ℝ) - x = e x - m from congrFun heq]
    exact hv.trans_lt hk

end BooleanAnalysis.GaussianSpace.MaxCut
