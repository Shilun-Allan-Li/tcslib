/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceRelaxation.Distance
import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceRelaxation.Polar
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.MetricSpace.Thickening

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Gaussian asymptotics of masked convex frontier tubes

## Main definitions

* A radial mask is the intersection of a spatial mask with a ray from an interior point.

## Main results

* A locally complete mask has the same first-order Gaussian mass as the full tube.
  The limiting coefficient is expressed by the convex gauge derivative in polar coordinates.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.4, equations (11.13)–(11.14).
-/

open Filter Set Metric MeasureTheory Asymptotics
open scoped Topology NNReal ENNReal

namespace BooleanAnalysis.GaussianSpace.ConvexSurface

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]

local notation "S" => sphere (0 : E) 1

/-- The radial section of a closed half-radius tube around a centered convex set. -/
private def radialTube (C : Set E) (u : S) (t : ℝ) : Set ℝ :=
  {r | 0 < r ∧ r • (u : E) ∈ cthickening (t / 2) (frontier C)}

/-- The normalized integral of a nonnegative radial density over the tube section. -/
private noncomputable def radialTubeMass (C : Set E) (w : S → ℝ → ℝ) (t : ℝ) (u : S) : ℝ≥0∞ :=
  (∫⁻ r in radialTube C u t, ENNReal.ofReal (w u r)) / ENNReal.ofReal t

omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- A positive-radius section can be expressed with the ordinary distance when its
frontier is nonempty. -/
private lemma radialTube_eq_infDist {C : Set E} (hFn : (frontier C).Nonempty) (u : S)
    {t : ℝ} (ht : 0 ≤ t) :
    radialTube C u t = {r | 0 < r ∧ infDist (r • (u : E)) (frontier C) ≤ t / 2} := by
  ext r
  simp only [radialTube, mem_setOf_eq, mem_cthickening_iff]
  change (_ ∧ _ ≤ _) ↔ (_ ∧ (EMetric.infEdist (r • (u : E)) (frontier C)).toReal ≤ _)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ t / 2),
    ENNReal.ofReal_toReal (Metric.infEdist_ne_top hFn)]

omit [InnerProductSpace ℝ E] [ProperSpace E] [BorelSpace E] in
/-- A measurable subset of directions and radii has a measurable radial section integral. -/
private lemma measurable_radial_section_integral {w : S → ℝ → ℝ} {A : Set (S × ℝ)}
    (hw : Measurable (Function.uncurry w)) (hA : MeasurableSet A) (t : ℝ) :
    Measurable (fun u : S => (∫⁻ r in {r | (u, r) ∈ A}, ENNReal.ofReal (w u r)) /
      ENNReal.ofReal t) := by
  have hm := (hw.ennreal_ofReal.indicator hA).lintegral_prod_right' (ν := volume)
  refine Measurable.div_const ?_ _
  convert hm using 1
  funext u
  rw [← lintegral_indicator (s := {r | (u, r) ∈ A})]
  · congr 1
  · exact hA.preimage (measurable_const.prodMk measurable_id)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma radialTube_subset_interval {C : Set E} {K : ℝ≥0}
    (hCv : Convex ℝ C) (hC : C ∈ 𝓝 0) (hK : LipschitzWith K (gauge C))
    (hFn : (frontier C).Nonempty) {u : S} {R t : ℝ} (hR : 0 < R)
    (hRu : R * gauge C (u : E) = 1) (ht : 0 ≤ t) :
    radialTube C u t ⊆ Icc (R - R * K * t / 2) (R + R * K * t / 2) := by
  rw [radialTube_eq_infDist hFn u ht]
  rintro r ⟨hr, hdist⟩
  have h := radial_frontier_localization hCv hC hK hR hRu hr hdist
  exact ⟨by linarith only [(abs_le.mp h).1], by linarith only [(abs_le.mp h).2]⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma radialTube_eq_empty_of_gauge_zero {C : Set E} {K : ℝ≥0}
    (hCv : Convex ℝ C) (hC : C ∈ 𝓝 0) (hK : LipschitzWith K (gauge C))
    (hFn : (frontier C).Nonempty) {u : S} (hu : gauge C (u : E) = 0)
    {t : ℝ} (ht : 0 ≤ t) (htK : (K : ℝ) * t < 1) :
    radialTube C u t = ∅ := by
  have hlevel : {z | gauge C z = 1} = frontier C :=
    Set.ext fun _ => gauge_eq_one_iff_mem_frontier hCv hC
  rw [radialTube_eq_infDist hFn u ht, Set.eq_empty_iff_forall_notMem]
  rintro r ⟨hr, hdist⟩
  have h := abs_sub_le_mul_infDist_level hK
    (hlevel.symm ▸ hFn) (r • (u : E))
  rw [hlevel, gauge_smul_of_nonneg hr.le, hu] at h
  simp only [smul_zero, zero_sub, abs_neg, abs_one] at h
  have hle := mul_le_mul_of_nonneg_left hdist K.coe_nonneg
  linarith

private lemma eventually_small_mul (K : ℝ≥0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (K : ℝ) * t < 1 :=
  (ContinuousAt.eventually_lt (x₀ := (0 : ℝ)) (f := fun t : ℝ => (K : ℝ) * t)
    (g := fun _ => 1) (by fun_prop) continuousAt_const (by simp)).filter_mono
    nhdsWithin_le_nhds

omit [MeasurableSpace E] [BorelSpace E] in
/-- On each finite ray, a tube quotient converges to the radial weight times the reciprocal
of the radial distance slope. On infinite rays the tube quotient is eventually zero.

**Proof sketch.** On a finite ray, the first-order distance estimate and the radial
localization bound give the assumptions of the scalar sublevel integral limit.
On an infinite ray, the gauge vanishes identically, so the Lipschitz gauge separates
the ray uniformly from the unit level set. -/
private lemma tendsto_radialTubeMass {C : Set E} {K : ℝ≥0} {w : S → ℝ → ℝ}
    (hCv : Convex ℝ C) (hC : C ∈ 𝓝 0) (hK : LipschitzWith K (gauge C))
    (hFn : (frontier C).Nonempty) (u : S)
    (hw : Continuous (w u)) (hw₀ : ∀ r > 0, 0 ≤ w u r)
    {L : E →L[ℝ] ℝ} (hd : ∀ (r : ℝ), 0 < r → HasFDerivAt (gauge C) L (r • (u : E))) :
    Tendsto (fun t => radialTubeMass C w t u) (𝓝[>] 0)
      (𝓝 (if 0 < gauge C (u : E) then
        ENNReal.ofReal (w u (gauge C (u : E))⁻¹ * ‖L‖ / gauge C (u : E)) else 0)) := by
  by_cases hu : 0 < gauge C (u : E)
  · let R := (gauge C (u : E))⁻¹
    have hR : 0 < R := inv_pos.mpr hu
    have hRu : R * gauge C (u : E) = 1 := inv_mul_cancel₀ hu.ne'
    have hLu : L (u : E) = gauge C (u : E) :=
      gauge_fderiv_apply_ray hR (hd R hR)
    have hL : 0 < ‖L‖ := norm_pos_iff.mpr (by
      intro h
      rw [h, ContinuousLinearMap.zero_apply] at hLu
      exact hu.ne' hLu.symm)
    have hzero : infDist (R • (u : E)) (frontier C) = 0 := by
      apply infDist_zero_of_mem
      rw [← gauge_eq_one_iff_mem_frontier hCv hC, gauge_smul_of_nonneg hR.le, smul_eq_mul, hRu]
    have hlocal : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ r > 0,
        infDist (r • (u : E)) (frontier C) ≤ t / 2 → |r - R| ≤ (R * K / 2) * t :=
      Eventually.of_forall fun _ _ hr hrt =>
        radial_frontier_localization hCv hC hK hR hRu hr hrt
    have hmd : Measurable (fun r : ℝ => infDist (r • (u : E)) (frontier C)) := by
      have hline : Continuous (fun r : ℝ => r • (u : E)) := continuous_id.smul continuous_const
      exact ((continuous_infDist_pt (s := frontier C)).comp hline).measurable
    have hlim := tendsto_radial_sublevel_integral hw hw₀ hmd
      hR (div_pos hu hL) hzero
      (tendsto_radial_frontier_infDist_div hCv hC hR hRu (hd R hR))
      hlocal
    rw [if_pos hu]
    have heq : w u R / (gauge C (u : E) / ‖L‖) = w u R * ‖L‖ / gauge C (u : E) := by
      rw [div_div_eq_mul_div]
    rw [heq] at hlim
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : 0 < t := ht
    rw [Function.comp_apply, ENNReal.ofReal_div_of_pos ht₀, radialTubeMass,
      radialTube_eq_infDist hFn u ht₀.le]
    congr 1
    apply ofReal_integral_eq_lintegral_ofReal
    · apply hw.integrableOn_Icc.mono_set
      rw [← radialTube_eq_infDist hFn u ht₀.le]
      exact radialTube_subset_interval hCv hC hK hFn hR hRu ht₀.le
    · exact (ae_restrict_mem (measurableSet_Ioi.inter
        (measurableSet_le hmd measurable_const))).mono fun r hr => hw₀ r hr.1
  · rw [if_neg hu]
    have hu₀ := le_antisymm (le_of_not_gt hu) (gauge_nonneg (u : E))
    refine (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, eventually_small_mul K] with t ht htK
    simp [radialTubeMass, radialTube_eq_empty_of_gauge_zero hCv hC hK hFn hu₀
      (mem_Ioi.mp ht).le htK]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A bound on the radial weight times radius gives an angularly uniform tube quotient
bound.

**Proof sketch.** Localization places the tube in an interval of length R K t,
and for K t < 1 all points of that interval have radius at least R/2. Hence their
weights are at most 2 M/R, which cancels the central radius in the resulting bound. -/
private lemma radialTubeMass_le {C : Set E} {K : ℝ≥0} {w : S → ℝ → ℝ} {M : ℝ}
    (hCv : Convex ℝ C) (hC : C ∈ 𝓝 0) (hK : LipschitzWith K (gauge C))
    (hFn : (frontier C).Nonempty) (hM : 0 ≤ M) (hB : ∀ u r, 0 < r → r * w u r ≤ M)
    (u : S) {t : ℝ} (ht : 0 < t) (htK : (K : ℝ) * t < 1) :
    radialTubeMass C w t u ≤ ENNReal.ofReal (2 * M * K) := by
  by_cases hu : 0 < gauge C (u : E)
  · let R := (gauge C (u : E))⁻¹
    have hR : 0 < R := inv_pos.mpr hu
    have hRu : R * gauge C (u : E) = 1 := inv_mul_cancel₀ hu.ne'
    let J := Icc (R - R * K * t / 2) (R + R * K * t / 2)
    have hsub : radialTube C u t ⊆ J := radialTube_subset_interval hCv hC hK hFn hR hRu ht.le
    have hsmall : R / 2 ≤ R - R * ↑K * t / 2 := by
      have h := mul_lt_mul_of_pos_left htK hR
      linarith only [h]
    have hweight : ∀ r ∈ J, w u r ≤ 2 * M / R := by
      intro r hr
      have hr₀ : 0 < r := (half_pos hR).trans_le (hsmall.trans hr.1)
      rw [le_div_iff₀ hR]
      by_cases hw₀ : 0 ≤ w u r
      · have h := mul_le_mul_of_nonneg_right (hsmall.trans hr.1) hw₀
        linarith only [h, hB u r hr₀]
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hw₀) hR.le).trans (by positivity)
    have hJ : MeasurableSet J := measurableSet_Icc
    have hmass : (∫⁻ r in radialTube C u t, ENNReal.ofReal (w u r)) ≤
        ENNReal.ofReal ((2 * M * K) * t) := by
      calc
        _ ≤ ∫⁻ r in J, ENNReal.ofReal (w u r) := lintegral_mono_set hsub
        _ ≤ ∫⁻ _ in J, ENNReal.ofReal (2 * M / R) :=
          setLIntegral_mono_ae' hJ (Eventually.of_forall fun r hr =>
            ENNReal.ofReal_le_ofReal (hweight r hr))
        _ = _ := by
          rw [setLIntegral_const, show volume J = ENNReal.ofReal (R * K * t) by
            dsimp [J]; rw [Real.volume_Icc]; congr 1; ring,
            ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * M / R)]
          congr 1
          field_simp
    unfold radialTubeMass
    refine (ENNReal.div_le_div_right hmass _).trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos ht, mul_div_cancel_right₀ _ ht.ne']
  · have hu₀ := le_antisymm (le_of_not_gt hu) (gauge_nonneg (u : E))
    simp [radialTubeMass, radialTube_eq_empty_of_gauge_zero hCv hC hK hFn hu₀ ht.le htK]

/-- The positive-radius section of a radial mask. -/
private def radialMaskSection (A : ℝ → Set E) (t : ℝ) (u : S) : Set ℝ :=
  {r | 0 < r ∧ r • (u : E) ∈ A t}

/-- The normalized weighted radial mass of a mask. -/
private noncomputable def radialMaskMass (A : ℝ → Set E) (w : S → ℝ → ℝ) (t : ℝ) (u : S) : ℝ≥0∞ :=
  (∫⁻ r in radialMaskSection A t u, ENNReal.ofReal (w u r)) / ENNReal.ofReal t

omit [MeasurableSpace E] [BorelSpace E] in
/-- On a fixed ray, a mask containing the tube locally at all frontier points eventually
has the full tube section.

**Proof sketch.** On a finite-radius ray, localization places the complete section in
every prescribed neighborhood of the frontier point for all sufficiently small thicknesses.
On an infinite ray the full tube is eventually empty. -/
private lemma eventually_radialMask_eq_radialTube {C : Set E} {K : ℝ≥0} {A : ℝ → Set E}
    (hCv : Convex ℝ C) (hC : C ∈ 𝓝 0) (hK : LipschitzWith K (gauge C))
    (hFn : (frontier C).Nonempty) (hsub : ∀ t, A t ⊆ cthickening (t / 2) (frontier C))
    (hcomplete : ∀ x ∈ frontier C, ∃ V ∈ 𝓝 x, ∀ᶠ t : ℝ in 𝓝[>] 0,
      V ∩ cthickening (t / 2) (frontier C) ⊆ A t) (u : S) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, radialMaskSection A t u = radialTube C u t := by
  have hsub' (t : ℝ) : radialMaskSection A t u ⊆ radialTube C u t :=
    fun _ hr => ⟨hr.1, hsub t hr.2⟩
  by_cases hu : 0 < gauge C (u : E)
  · let R := (gauge C (u : E))⁻¹
    have hR : 0 < R := inv_pos.mpr hu
    have hRu : R * gauge C (u : E) = 1 := inv_mul_cancel₀ hu.ne'
    have hRu_mem : R • (u : E) ∈ frontier C := by
      rw [← gauge_eq_one_iff_mem_frontier hCv hC, gauge_smul_of_nonneg hR.le, smul_eq_mul, hRu]
    obtain ⟨V, hV, hVt⟩ := hcomplete _ hRu_mem
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, (R * K / 2) * t < ε :=
      (ContinuousAt.eventually_lt (x₀ := (0 : ℝ)) (f := fun t : ℝ => (R * K / 2) * t)
        (g := fun _ => ε) (by fun_prop) continuousAt_const
        (by simpa using hε)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hsmall, hVt] with t ht h₁ h₂
    refine (hsub' t).antisymm fun r hr => ⟨hr.1, h₂ ⟨hball ?_, hr.2⟩⟩
    rw [mem_ball, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp u.2, mul_one]
    rw [radialTube_eq_infDist hFn u (mem_Ioi.mp ht).le] at hr
    exact (radial_frontier_localization hCv hC hK hR hRu hr.1 hr.2).trans_lt h₁
  · have hu₀ := le_antisymm (le_of_not_gt hu) (gauge_nonneg (u : E))
    filter_upwards [self_mem_nhdsWithin, eventually_small_mul K] with t ht htK
    apply (hsub' t).antisymm
    rw [radialTube_eq_empty_of_gauge_zero hCv hC hK hFn hu₀ (mem_Ioi.mp ht).le htK]
    exact empty_subset _

/-- Locally complete measurable masks have the same weighted angular limit as the full
frontier tube.

**Proof sketch.** The full tube uniform bound dominates the masked integrals. Their
pointwise limits agree with the full tube since the sections eventually coincide
on each ray. Apply dominated convergence on the sphere. -/
private lemma tendsto_lintegral_radialMaskMass {C : Set E} {K : ℝ≥0} {w : S → ℝ → ℝ} {M : ℝ}
    (hCv : Convex ℝ C) (hC : C ∈ 𝓝 0) (hK : LipschitzWith K (gauge C))
    (hFn : (frontier C).Nonempty) (hM : 0 ≤ M) (hB : ∀ u r, 0 < r → r * w u r ≤ M)
    (hw : Measurable (Function.uncurry w)) (hwc : ∀ u, Continuous (w u))
    (hw₀ : ∀ u r, 0 < r → 0 ≤ w u r) {μ : Measure S} [IsFiniteMeasure μ]
    (hae : ∀ᵐ u : S ∂μ, ∃ L : E →L[ℝ] ℝ, ∀ (r : ℝ), 0 < r →
      HasFDerivAt (gauge C) L (r • (u : E)))
    {A : ℝ → Set E} (hAm : ∀ t, MeasurableSet (A t))
    (hsub : ∀ t, A t ⊆ cthickening (t / 2) (frontier C))
    (hcomplete : ∀ x ∈ frontier C, ∃ V ∈ 𝓝 x, ∀ᶠ t : ℝ in 𝓝[>] 0,
      V ∩ cthickening (t / 2) (frontier C) ⊆ A t) :
    Tendsto (fun t => ∫⁻ u, radialMaskMass A w t u ∂μ) (𝓝[>] 0)
      (𝓝 (∫⁻ u : S,
        if 0 < gauge C (u : E) then
          ENNReal.ofReal (w u (gauge C (u : E))⁻¹ *
            ‖fderiv ℝ (gauge C) ((gauge C (u : E))⁻¹ • (u : E))‖ / gauge C (u : E))
        else 0 ∂μ)) := by
  apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal (2 * M * K))
  · refine Eventually.of_forall fun t => ?_
    have hm : MeasurableSet {z : S × ℝ | z.2 ∈ radialMaskSection A t z.1} :=
      (measurableSet_Ioi.preimage measurable_snd).inter ((hAm t).preimage (by fun_prop))
    exact measurable_radial_section_integral hw hm t
  · filter_upwards [self_mem_nhdsWithin, eventually_small_mul K] with t ht htK
    exact Eventually.of_forall fun u =>
      (ENNReal.div_le_div_right (lintegral_mono_set (show radialMaskSection A t u ⊆ radialTube C u t
        from fun _ hr => ⟨hr.1, hsub t hr.2⟩)) _).trans
        (radialTubeMass_le hCv hC hK hFn hM hB u ht htK)
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  · filter_upwards [hae] with u hu
    obtain ⟨L, hL⟩ := hu
    have heq : (fun t => radialTubeMass C w t u) =ᶠ[𝓝[>] 0]
        (fun t => radialMaskMass A w t u) := by
      filter_upwards [eventually_radialMask_eq_radialTube hCv hC hK hFn hsub hcomplete u] with t ht
      simp only [radialTubeMass, radialMaskMass, ht]
    have hlim := (tendsto_radialTubeMass hCv hC hK hFn u (hwc u) (hw₀ u) hL).congr' heq
    by_cases hpos : 0 < gauge C (u : E)
    · rw [if_pos hpos, (hL _ (inv_pos.mpr hpos)).fderiv]
      simpa only [if_pos hpos] using hlim
    · rw [if_neg hpos]
      simpa only [if_neg hpos] using hlim

end Radial

open ThresholdFunctions

local notation "E" n => EuclideanSpace ℝ (Fin n)
local notation "S" n => sphere (0 : E n) 1
local notation "γ" n => Measure.pi (fun _ : Fin n => standardGaussianMeasure)


/-- A Gaussian mask becomes its normalized radial mass after moving the polar origin. -/
private lemma gaussian_mask_quotient_eq_lintegral_radialMaskMass {n : ℕ}
    (hn : 0 < n) (c : E n) (A : ℝ → Set (E n)) {t : ℝ}
    (hAm : MeasurableSet (A t)) :
    (γ n) {x | (WithLp.toLp 2 x : E n) - c ∈ A t} / ENNReal.ofReal t =
      ∫⁻ u : S n, radialMaskMass A (shiftedGaussianRadialWeight c) t u ∂(volume : Measure (E n)).toSphere := by
  have hF : MeasurableSet {x : E n | x - c ∈ A t} :=
    hAm.preimage (measurable_id.sub measurable_const)
  change (γ n) {x | WithLp.toLp 2 x ∈ {z : E n | z - c ∈ A t}} / ENNReal.ofReal t = _
  rw [gaussianPi_mask_div_eq_shifted_polar hn c hF t]
  apply lintegral_congr
  intro u
  simp [radialMaskMass, radialMaskSection, add_sub_cancel_left]

/-- The tube limit for a centered convex set, expressed in Gaussian coordinates translated
by an arbitrary center, also holds for locally complete masks. [OD14, §11.4, equation (11.13)]
The mask is constrained to cover the full tube near every point on the frontier.

**Proof sketch.** Rewrite the Gaussian quotient as a shifted polar integral. The radial
weight times radius is uniformly bounded, so the masked tube dominated convergence theorem
applies. If the frontier is empty, the masks and the angular coefficient vanish. -/
lemma tendsto_gaussian_shifted_frontier_mask {n : ℕ} (hn : 0 < n) (c : E n)
    {C : Set (E n)} {K : ℝ≥0} (hCv : Convex ℝ C) (hC : C ∈ 𝓝 0)
    (hK : LipschitzWith K (gauge C))
    (hae : ∀ᵐ u : S n ∂(volume : Measure (E n)).toSphere,
      ∃ L : (E n) →L[ℝ] ℝ, ∀ (r : ℝ), 0 < r →
        HasFDerivAt (gauge C) L (r • (u : E n)))
    {A : ℝ → Set (E n)} (hAm : ∀ t, MeasurableSet (A t))
    (hsub : ∀ t, A t ⊆ cthickening (t / 2) (frontier C))
    (hcomplete : ∀ x ∈ frontier C, ∃ V ∈ 𝓝 x, ∀ᶠ t : ℝ in 𝓝[>] 0,
      V ∩ cthickening (t / 2) (frontier C) ⊆ A t) :
    Tendsto (fun t => (γ n) {x | (WithLp.toLp 2 x : E n) - c ∈ A t} / ENNReal.ofReal t)
      (𝓝[>] 0) (𝓝 (∫⁻ u : S n,
        if 0 < gauge C (u : E n) then
          ENNReal.ofReal (shiftedGaussianRadialWeight c u (gauge C (u : E n))⁻¹ *
            ‖fderiv ℝ (gauge C) ((gauge C (u : E n))⁻¹ • (u : E n))‖ / gauge C (u : E n))
        else 0 ∂(volume : Measure (E n)).toSphere)) := (by
  rcases (frontier C).eq_empty_or_nonempty with hEmpty | hNonempty
  · have hA (t : ℝ) : A t = ∅ := by
      apply subset_empty_iff.mp
      simpa [hEmpty] using hsub t
    have hg (u : S n) : ¬ 0 < gauge C (u : E n) := by
      intro h
      have hmem : (gauge C (u : E n))⁻¹ • (u : E n) ∈ frontier C := by
        rw [← gauge_eq_one_iff_mem_frontier hCv hC, gauge_smul_of_nonneg (by positivity),
          smul_eq_mul, inv_mul_cancel₀ h.ne']
      simp [hEmpty] at hmem
    simp [hA, hg]
  · obtain ⟨M, hM, hB⟩ := shiftedGaussianRadialWeight_mul_bounded c
    have hw : Measurable (Function.uncurry (shiftedGaussianRadialWeight c)) := by
      exact (continuous_shiftedGaussianRadialWeight c).measurable
    have hwc (u : S n) : Continuous (shiftedGaussianRadialWeight c u) := by
      exact (continuous_shiftedGaussianRadialWeight c).comp
        (continuous_const.prodMk continuous_id)
    have hw₀ (u : S n) (r : ℝ) (hr : 0 < r) : 0 ≤ shiftedGaussianRadialWeight c u r := by
      exact shiftedGaussianRadialWeight_nonneg c u hr.le
    refine (tendsto_lintegral_radialMaskMass hCv hC hK hNonempty hM (fun u r hr => hB u r hr.le)
      hw hwc hw₀ hae
      hAm hsub hcomplete).congr fun t => ?_
    exact (gaussian_mask_quotient_eq_lintegral_radialMaskMass hn c A (hAm t)).symm
)

end BooleanAnalysis.GaussianSpace.ConvexSurface
