/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceArea

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Upper bounds on rotation perimeter by smooth approximations

## Main definitions

The existing Gaussian rotation and Gaussian directional derivatives are reused.

## Main results

A uniform bound on the Gaussian gradient integrals along a tail of smooth
indicator approximations bounds the Gaussian surface area.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.4, Definition 11.48 and equation (11.14).
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace BooleanAnalysis.GaussianSpace

open ThresholdFunctions

private abbrev Vec (n : ℕ) := Fin n → ℝ
private abbrev Pair (n : ℕ) := Vec n × Vec n
local notation "γ" => Measure.pi (fun _ : Fin _ => standardGaussianMeasure)
local notation "ρ" => ContinuousLinearMap.rotation

private local instance : IsProbabilityMeasure standardGaussianMeasure :=
  standardGaussianMeasure_eq ▸ inferInstance

/-- The velocity along the Gaussian rotation is its second rotated coordinate. -/
private lemma hasDerivAt_rotation_fst {n : ℕ} (z : Pair n) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (ρ u z).1) (ρ t z).2 t := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa only [ContinuousLinearMap.rotation_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    using ((Real.hasDerivAt_cos t).mul_const (z.1 i)).add
      ((Real.hasDerivAt_sin t).mul_const (z.2 i))

/-- The absolute change of a smooth function along a rotation is bounded by the
integrated absolute directional derivative along its arc. -/
private lemma ofReal_rotation_diff_le {n : ℕ} {f : Vec n → ℝ}
    {L : Vec n → Vec n →L[ℝ] ℝ} (hf : ∀ x, HasFDerivAt f (L x) x)
    (hL : Continuous L) {θ : ℝ} (hθ : 0 ≤ θ) (z : Pair n) :
    ENNReal.ofReal |f (ρ θ z).1 - f z.1| ≤
      ∫⁻ t in Set.Ioc 0 θ, ENNReal.ofReal |L (ρ t z).1 (ρ t z).2| := by
  let q := fun t : ℝ => L (ρ t z).1 (ρ t z).2
  have hcurve : Continuous (fun t : ℝ => ρ t z) := by
    simp only [ContinuousLinearMap.rotation_apply]
    fun_prop
  have hq : Continuous q :=
    (hL.comp (continuous_fst.comp hcurve)).clm_apply (continuous_snd.comp hcurve)
  have hFTC : (∫ t in 0..θ, q t) = f (ρ θ z).1 - f z.1 := by
    convert intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hf (ρ t z).1).comp_hasDerivAt t (hasDerivAt_rotation_fst z t))
      (hq.intervalIntegrable 0 θ) using 1
    simp [ContinuousLinearMap.rotation_apply]
  rw [← hFTC, ← ofReal_integral_eq_lintegral_ofReal
    ((hq.abs.intervalIntegrable 0 θ).1) (Eventually.of_forall fun t => abs_nonneg (q t))]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [Real.norm_eq_abs, intervalIntegral.integral_of_le hθ] using
      intervalIntegral.norm_integral_le_integral_norm hθ (f := q))

/-- The expected absolute rotation difference is at most the angle times the
expected absolute Gaussian directional derivative.

**Proof sketch.** Integrate the pointwise bound along the rotation arc. Exchange
the Gaussian and angle integrals, then use rotation invariance to remove the
angle from the Gaussian directional integral. -/
private lemma lintegral_rotation_diff_le {n : ℕ} {f : Vec n → ℝ}
    {L : Vec n → Vec n →L[ℝ] ℝ} (hf : ∀ x, HasFDerivAt f (L x) x)
    (hL : Continuous L) {θ : ℝ} (hθ : 0 ≤ θ) :
    (∫⁻ z : Pair n, ENNReal.ofReal |f (ρ θ z).1 - f z.1| ∂((γ).prod γ)) ≤
      ENNReal.ofReal θ *
        (∫⁻ z : Pair n, ENNReal.ofReal |L z.1 z.2| ∂((γ).prod γ)) := by
  let G (z : Pair n) := ENNReal.ofReal |L z.1 z.2|
  have hG : Measurable G := by fun_prop
  have hrot : Continuous (fun p : Pair n × ℝ => ρ p.2 p.1) := by
    simp only [ContinuousLinearMap.rotation_apply]
    fun_prop
  calc
    _ ≤ ∫⁻ z : Pair n, (∫⁻ t in Set.Ioc 0 θ, G (ρ t z)) ∂((γ).prod γ) :=
      lintegral_mono (ofReal_rotation_diff_le hf hL hθ)
    _ = ∫⁻ t in Set.Ioc 0 θ, ∫⁻ z : Pair n, G (ρ t z) ∂((γ).prod γ) :=
      lintegral_lintegral_swap (f := fun z t => G (ρ t z))
        (hG.comp hrot.measurable).aemeasurable
    _ = _ := by
      have ht (t : ℝ) :
          (∫⁻ z : Pair n, G (ρ t z) ∂((γ).prod γ)) = ∫⁻ z : Pair n, G z ∂((γ).prod γ) := by
        rw [← lintegral_map hG (measurePreserving_gaussianRotation t).measurable,
          (measurePreserving_gaussianRotation t).map_eq]
      simp only [ht, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      rw [mul_comm]

/-- Upper bound rotation perimeter by a uniform bound on the Gaussian gradient
integrals of smooth approximations of the indicator. [OD14, §11.4]

**Proof sketch.** At any positive angle use the directional variation bound
for each approximant and integrate out the Gaussian direction. Fatou's lemma
passes this bound to the indicator. The positive-angle limit then gives the
surface-area bound. -/
theorem surfaceArea_le_of_gradient_approximation {n : ℕ} {A : Set (Fin n → ℝ)}
    {f : ℕ → (Fin n → ℝ) → ℝ} {L : ℕ → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ}
    (hA : MeasurableSet A) (hf : ∀ k x, HasFDerivAt (f k) (L k x) x)
    (hL : ∀ k, Continuous (L k))
    (hlim : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (A.indicator (fun _ => 1) x)))
    {C : ℝ≥0∞}
    (hbound : ∀ᶠ k in atTop, (∫⁻ x, ENNReal.ofReal (Real.sqrt (∑ i, (L k x (Pi.single i 1)) ^ 2)) ∂γ)
        ≤ C) :
    gaussianSurfaceArea A ≤ C := by
  have hmoment : ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
      ENNReal.ofReal (2 * standardGaussianPDF 0) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), gaussian_surface_normalization,
      ENNReal.ofReal_one]
  apply le_of_tendsto (surfaceArea_rotation_limit hA)
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  change 0 < θ at hθ
  let R : Pair n → Vec n := fun z => (ρ θ z).1
  let D : Set (Pair n) := {z | ¬ (z.1 ∈ A ↔ R z ∈ A)}
  have hR : Measurable R := measurable_fst.comp (measurePreserving_gaussianRotation θ).measurable
  have hD : MeasurableSet D :=
    measurableSet_indicatorDisagreement hA measurable_fst hR
  let q (k : ℕ) (z : Pair n) := ENNReal.ofReal |f k (R z) - f k z.1|
  have hq (k : ℕ) : Measurable (q k) := by
    have hc : Continuous (f k) := continuous_iff_continuousAt.mpr fun x => (hf k x).continuousAt
    exact (((hc.measurable.comp hR).sub (hc.measurable.comp measurable_fst)).abs).ennreal_ofReal
  have hosc : ((γ).prod γ) D ≤ ENNReal.ofReal θ *
      (C * ENNReal.ofReal (2 * standardGaussianPDF 0)) := calc
    _ = ∫⁻ z : Pair n, liminf (fun k => q k z) atTop ∂((γ).prod γ) := by
      rw [← lintegral_indicator_one hD]
      apply lintegral_congr
      intro z
      have ht : Tendsto (fun k => q k z) atTop
          (𝓝 (ENNReal.ofReal |A.indicator (fun _ => 1) (R z) -
            A.indicator (fun _ => 1) z.1|)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (((hlim (R z)).sub (hlim z.1)).abs)
      rw [ht.liminf_eq]
      by_cases hx : z.1 ∈ A <;> by_cases hy : R z ∈ A <;>
        simp [D, hx, hy]
    _ ≤ liminf (fun k => ∫⁻ z : Pair n, q k z ∂((γ).prod γ)) atTop :=
      lintegral_liminf_le hq
    _ ≤ _ := by
      refine (liminf_le_liminf ?_).trans (liminf_const
        (ENNReal.ofReal θ * (C * ENNReal.ofReal (2 * standardGaussianPDF 0)))).le
      filter_upwards [hbound] with k hk
      refine (lintegral_rotation_diff_le (hf k) (hL k) hθ.le).trans ?_
      rw [lintegral_gaussianLinearMap_family _ (hL k)]
      exact mul_le_mul_left' (mul_le_mul_right' hk _) _
  have hmass : ENNReal.ofReal (rotationSensitivity A θ) = ((γ).prod γ) D := by
    rw [rotationSensitivity_eq, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    congr 1
  rw [ENNReal.ofReal_div_of_pos hθ, ENNReal.ofReal_mul (Real.sqrt_nonneg _), hmass]
  apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hθ)) ENNReal.ofReal_ne_top).mpr
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
        (ENNReal.ofReal θ * (C * ENNReal.ofReal (2 * standardGaussianPDF 0))) :=
      mul_le_mul_left' hosc _
    _ = C * ENNReal.ofReal θ := by
      rw [show ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
        (ENNReal.ofReal θ * (C * ENNReal.ofReal (2 * standardGaussianPDF 0))) =
        (ENNReal.ofReal (Real.sqrt (Real.pi / 2)) * ENNReal.ofReal (2 * standardGaussianPDF 0)) *
        (C * ENNReal.ofReal θ) by ac_rfl, hmoment, one_mul]

end BooleanAnalysis.GaussianSpace
