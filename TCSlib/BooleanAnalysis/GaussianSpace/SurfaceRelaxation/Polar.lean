/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Dual
import TCSlib.BooleanAnalysis.GaussianSpace.Noise.Fourier
import TCSlib.BooleanAnalysis.GaussianSpace.RadialGaussian
import TCSlib.BooleanAnalysis.GaussianSpace.SmoothVariation

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Polar integration for convex Gaussian surface area

## Main definitions

* `shiftedGaussianRadialWeight` is the Gaussian density times the radial Jacobian on a ray
  from a specified center.

## Main results

* `gaussianPi_mask_div_eq_shifted_polar` and
  `gaussianPi_prod_mask_div_eq_shifted_polar` express normalized Gaussian masks in polar
  coordinates.
* `shiftedGaussianRadialWeight_mul_bounded` and
  `shiftedGaussianRadialWeight_mass_bounded` bound radial weights and masses uniformly
  in direction.
* `lintegral_gaussian_radial_velocity` averages the first-order boundary velocity over
  Gaussian directions.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §§11.1 and 11.4.
-/

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal

namespace BooleanAnalysis.GaussianSpace.ConvexSurface

open ThresholdFunctions

local notation "E" n => EuclideanSpace ℝ (Fin n)
local notation "S" n => sphere (0 : E n) 1

/-- The product law in translated polar coordinates, preserving the angular
dependence of its Gaussian density. [OD14, §11.1, product Gaussian law]

**Proof sketch.** Replace the law by the Euclidean Gaussian density, translate
Lebesgue measure by the chosen center, and disintegrate into radial and sphere
measures using the polar homeomorphism. -/
private lemma lintegral_gaussianPi_shifted_polar {n : ℕ} (hn : 0 < n) (c : E n)
    {f : (E n) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : Fin n → ℝ, f (WithLp.toLp 2 x)
      ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure)) =
    ∫⁻ u : S n, ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹ ^ n) * r ^ (n - 1) *
        Real.exp (-‖c + r • (u : E n)‖ ^ 2 / 2)) * f (c + r • (u : E n))
      ∂(volume : Measure ℝ) ∂(volume : Measure (E n)).toSphere := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let ρ (x : E n) := ENNReal.ofReal
    (((Real.sqrt (2 * Real.pi))⁻¹ ^ n) * Real.exp (-‖x‖ ^ 2 / 2)) * f x
  have hρ : Measurable ρ := by fun_prop
  let μ : Measure (E n) := volume
  let T := homeomorphUnitSphereProd (E n)
  calc
    _ = ∫⁻ x : E n, ρ x ∂μ := by
      simp_rw [standardGaussianMeasure_eq]
      rw [pi_gaussianReal_eq_withDensity (fun _ => 0) 1 one_ne_zero,
        lintegral_withDensity_eq_lintegral_mul]
      · simp_rw [prod_standardGaussianPDF_eq_radial]
        exact (PiLp.volume_preserving_toLp (Fin n)).lintegral_comp hρ
      · exact (Finset.measurable_prod _ fun i _ =>
          (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)).ennreal_ofReal
      · exact hf.comp (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm.measurable
    _ = ∫⁻ x : E n, ρ (c + x) ∂μ :=
      ((measurePreserving_add_left μ c).lintegral_comp hρ).symm
    _ = ∫⁻ x : ({(0 : E n)}ᶜ : Set (E n)), ρ (c + x.1) ∂(μ.comap (↑)) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x => ρ (c + x)),
        restrict_compl_singleton]
    _ = ∫⁻ z : (S n) × Ioi (0 : ℝ), ρ (c + z.2.1 • (z.1 : E n))
          ∂μ.toSphere.prod (Measure.volumeIoiPow (n - 1)) := by
      have hpres := μ.measurePreserving_homeomorphUnitSphereProd
      rw [finrank_euclideanSpace, Fintype.card_fin] at hpres
      change MeasurePreserving T _ _ at hpres
      simpa only [Homeomorph.symm_apply_apply, T, homeomorphUnitSphereProd_symm_apply_coe]
        using hpres.lintegral_comp_emb T.measurableEmbedding
          (fun z => ρ (c + ((T.symm z).1 : E n)))
    _ = _ := by
      have hprod : Measurable (fun z : (S n) × Ioi (0 : ℝ) =>
          ρ (c + z.2.1 • (z.1 : E n))) := by
        exact hρ.comp (by fun_prop)
      rw [lintegral_prod _ hprod.aemeasurable]
      apply lintegral_congr
      intro u
      have hmeas : Measurable (fun r : Ioi (0 : ℝ) => ρ (c + r.1 • (u : E n))) :=
        hρ.comp (by fun_prop)
      change (∫⁻ r : Ioi (0 : ℝ), ρ (c + r.1 • (u : E n))
        ∂Measure.volumeIoiPow (n - 1)) = _
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
        (by fun_prop) hmeas]
      simp only [Pi.mul_apply]
      rw [lintegral_subtype_comap measurableSet_Ioi
        (fun r => ENNReal.ofReal (r ^ (n - 1)) * ρ (c + r • (u : E n)))]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      simp only [ρ]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
      congr 2
      ring

/-- Translating the center of polar coordinates preserves boundedness of the
radial Gaussian weights, uniformly in angle.

**Proof sketch.** For radii at least twice the norm of the center, the norm of
the shifted point exceeds half the radius. For smaller radii, bound the Gaussian
factor by one and the polynomial by its value at that cutoff. -/
private lemma shifted_radial_gaussian_weight_bounded {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (c : V) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : V) (r : ℝ), ‖u‖ = 1 → 0 ≤ r →
      r ^ k * Real.exp (-‖c + r • u‖ ^ 2 / 2) ≤ M := by
  obtain ⟨M, hM, hbound⟩ := radial_gaussian_weight_bounded k
  refine ⟨max ((2 : ℝ) ^ k * M) ((2 * ‖c‖) ^ k),
    (mul_nonneg (by positivity) hM).trans (le_max_left _ _), ?_⟩
  intro u r hu hr
  by_cases h : 2 * ‖c‖ ≤ r
  · have htri := norm_add_le (-c) (c + r • u)
    rw [← add_assoc, neg_add_cancel, zero_add, norm_neg, norm_smul,
      Real.norm_of_nonneg hr, hu, mul_one] at htri
    have hnorm : r / 2 ≤ ‖c + r • u‖ := by linarith
    have hsq : (r / 2) ^ 2 ≤ ‖c + r • u‖ ^ 2 := by gcongr
    calc
      _ ≤ r ^ k * Real.exp (-(r / 2) ^ 2 / 2) := by gcongr
      _ = (2 : ℝ) ^ k * ((r / 2) ^ k * Real.exp (-(r / 2) ^ 2 / 2)) := by
        rw [← mul_assoc, ← mul_pow]; ring_nf
      _ ≤ _ := (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (hbound (r / 2) (by positivity))) (by positivity)).trans
          (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    calc
      _ ≤ r ^ k * 1 := by
        gcongr
        exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖c + r • u‖])
      _ ≤ _ := by
        rw [mul_one]
        gcongr
        exact le_of_not_ge h

/-- A translated Gaussian on any unit ray has a centered Gaussian upper
bound with a larger variance.

**Proof sketch.** Bound the radius by the norm of the translated point plus
the norm of the center, and square this triangle inequality. -/
private lemma shifted_radial_gaussian_exp_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (c u : V) (r : ℝ) (hu : ‖u‖ = 1) (hr : 0 ≤ r) :
    Real.exp (-‖c + r • u‖ ^ 2 / 2) ≤
      Real.exp (‖c‖ ^ 2 / 2) * Real.exp (-r ^ 2 / 4) := by
  have htri := norm_add_le (-c) (c + r • u)
  rw [← add_assoc, neg_add_cancel, zero_add, norm_neg, norm_smul,
    Real.norm_of_nonneg hr, hu, mul_one] at htri
  have hsq : r ^ 2 ≤ (‖c‖ + ‖c + r • u‖) ^ 2 := by gcongr
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [hsq, sq_nonneg (‖c‖ - ‖c + r • u‖)]

/-- The radial mass along each translated unit ray is uniformly bounded,
independently of its direction.

**Proof sketch.** A Gaussian with larger variance dominates the translated
Gaussian on each ray. Its product with any fixed radial power is integrable. -/
private lemma shifted_radial_gaussian_mass_bounded {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (c : V) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : V, ‖u‖ = 1 →
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal
        (r ^ k * Real.exp (-‖c + r • u‖ ^ 2 / 2))) ≤ ENNReal.ofReal M := by
  let w (r : ℝ) := Real.exp (‖c‖ ^ 2 / 2) * (r ^ k * Real.exp (-r ^ 2 / 4))
  have hw : Integrable w := by
    have hb := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/4)
      (s := (k : ℝ)) (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
    apply Integrable.const_mul (c := Real.exp (‖c‖ ^ 2 / 2))
    convert hb using 1
    funext r
    rw [Real.rpow_natCast]
    congr 2
    ring
  have hwnonneg : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ w r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (pow_nonneg hr.le _) (Real.exp_pos _).le)
  refine ⟨∫ r in Ioi (0 : ℝ), w r, integral_nonneg_of_ae hwnonneg, ?_⟩
  intro u hu
  rw [ofReal_integral_eq_lintegral_ofReal hw.restrict hwnonneg]
  apply setLIntegral_mono' measurableSet_Ioi
  intro r hr
  apply ENNReal.ofReal_le_ofReal
  dsimp only [w]
  rw [← mul_left_comm]
  exact mul_le_mul_of_nonneg_left (shifted_radial_gaussian_exp_le c u r hu hr.le)
    (pow_nonneg hr.le _)

/-- The Euclidean Gaussian density evaluated on a ray from the given
center, including the radial Jacobian. [OD14, §11.1, product Gaussian law] -/
noncomputable def shiftedGaussianRadialWeight {n : ℕ} (c : E n)
    (u : S n) (r : ℝ) : ℝ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ ^ n) * r ^ (n - 1) *
    Real.exp (-‖c + r • (u : E n)‖ ^ 2 / 2)

/-- The translated Gaussian radial weight is jointly continuous in the
direction and radius. -/
lemma continuous_shiftedGaussianRadialWeight {n : ℕ} (c : E n) :
    Continuous (fun z : (S n) × ℝ => shiftedGaussianRadialWeight c z.1 z.2) := by
  unfold shiftedGaussianRadialWeight
  fun_prop

/-- The translated Gaussian radial weight is nonnegative at nonnegative
radii. -/
lemma shiftedGaussianRadialWeight_nonneg {n : ℕ} (c : E n)
    (u : S n) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ shiftedGaussianRadialWeight c u r := by
  unfold shiftedGaussianRadialWeight
  positivity

local notation "γ" n => Measure.pi (fun _ : Fin n => standardGaussianMeasure)
local notation "σ" n => Measure.toSphere (volume : Measure (E n))

/-- Gaussian mass of a measurable Euclidean mask, divided by a width, is
the sphere integral of the normalized masses on the shifted rays.

**Proof sketch.** Apply the translated polar formula to the indicator.
On each ray the indicator restricts the radial integration to the section
of the mask. Move the common width into the outer integral. -/
lemma gaussianPi_mask_div_eq_shifted_polar {n : ℕ} (hn : 0 < n) (c : E n)
    {A : Set (E n)} (hA : MeasurableSet A) (t : ℝ) :
    (γ n) {x | (WithLp.toLp 2 x : E n) ∈ A} / ENNReal.ofReal t =
    ∫⁻ u : S n, (∫⁻ r in {r : ℝ | 0 < r ∧ c + r • (u : E n) ∈ A},
      ENNReal.ofReal (shiftedGaussianRadialWeight c u r)) / ENNReal.ofReal t
      ∂(σ n) := by
  let f := A.indicator (1 : (E n) → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hA
  have hm : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → E n) :=
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm.measurable
  have hleft : (γ n) {x | (WithLp.toLp 2 x : E n) ∈ A} =
      ∫⁻ x : Fin n → ℝ, f (WithLp.toLp 2 x) ∂(γ n) := by
    simpa only [f, Set.indicator_one_preimage] using
      (lintegral_indicator_one (μ := γ n) (hA.preimage hm)).symm
  rw [hleft, lintegral_gaussianPi_shifted_polar hn c hf]
  let F (u : S n) (r : ℝ) :=
    ENNReal.ofReal (shiftedGaussianRadialWeight c u r) * f (c + r • (u : E n))
  have hF : Measurable (Function.uncurry F) := by
    apply (continuous_shiftedGaussianRadialWeight c).measurable.ennreal_ofReal.mul
    exact hf.comp (by fun_prop)
  change (∫⁻ u : S n, ∫⁻ r in Ioi (0 : ℝ), F u r ∂(volume : Measure ℝ)
    ∂(σ n)) / ENNReal.ofReal t = _
  simp_rw [div_eq_mul_inv]
  rw [← lintegral_mul_const _ (hF.lintegral_prod_right (ν := volume.restrict (Ioi (0 : ℝ))))]
  apply lintegral_congr
  intro u
  congr 1
  have hmeas : Measurable (fun r : ℝ => c + r • (u : E n)) := by fun_prop
  have heq : F u = ((fun r : ℝ => c + r • (u : E n)) ⁻¹' A).indicator
      (fun r => ENNReal.ofReal (shiftedGaussianRadialWeight c u r)) := by
    funext r
    by_cases hr : c + r • (u : E n) ∈ A
    · simp only [F, f, Set.indicator_of_mem hr,
        Set.indicator_of_mem (show r ∈ (fun s : ℝ => c + s • (u : E n)) ⁻¹' A from hr), Pi.one_apply, mul_one]
    · simp only [F, f, Set.indicator_of_notMem hr,
        Set.indicator_of_notMem (show r ∉ (fun s : ℝ => c + s • (u : E n)) ⁻¹' A from hr), mul_zero]
  rw [heq, setLIntegral_indicator (hA.preimage hmeas), inter_comm]
  rfl

/-- Gaussian product mass of a measurable Euclidean crossing mask divided
by the angle is the integral of its normalized radial sections.

**Proof sketch.** Apply Tonelli in the Gaussian direction, then the
translated polar formula on each slice. Apply Tonelli again to group
the sphere point and the Gaussian direction. -/
lemma gaussianPi_prod_mask_div_eq_shifted_polar {n : ℕ} (hn : 0 < n) (c : E n)
    {G : Set ((E n) × (Fin n → ℝ))} (hG : MeasurableSet G) (t : ℝ) :
    ((γ n).prod (γ n)) {z | (WithLp.toLp 2 z.1, z.2) ∈ G} / ENNReal.ofReal t =
    ∫⁻ z : (S n) × (Fin n → ℝ), (∫⁻ r in Ioi (0 : ℝ),
      G.indicator 1 (c + r • (z.1 : E n), z.2) *
      ENNReal.ofReal (shiftedGaussianRadialWeight c z.1 r)) / ENNReal.ofReal t
      ∂((σ n).prod (γ n)) := by
  letI : IsProbabilityMeasure standardGaussianMeasure := by
    unfold standardGaussianMeasure
    infer_instance
  let f := G.indicator (1 : ((E n) × (Fin n → ℝ)) → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hG
  have hm : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → E n) :=
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm.measurable
  have hm' : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      (WithLp.toLp 2 z.1, z.2) : _ → (E n) × (Fin n → ℝ)) :=
    (hm.comp measurable_fst).prodMk measurable_snd
  have hmF : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      f (WithLp.toLp 2 z.1, z.2)) := hf.comp hm'
  have hleft : ((γ n).prod (γ n)) {z | (WithLp.toLp 2 z.1, z.2) ∈ G} =
      ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ), f (WithLp.toLp 2 z.1, z.2)
        ∂((γ n).prod (γ n)) := by
    simpa only [f, Set.indicator_one_preimage] using
      (lintegral_indicator_one (μ := (γ n).prod (γ n)) (hG.preimage hm')).symm
  rw [hleft, lintegral_prod_symm' _ hmF]
  let F (z : (S n) × (Fin n → ℝ)) (r : ℝ) :=
    f (c + r • (z.1 : E n), z.2) * ENNReal.ofReal (shiftedGaussianRadialWeight c z.1 r)
  have hax : Measurable (fun p : ((S n) × (Fin n → ℝ)) × ℝ =>
      (c + p.2 • (p.1.1 : E n), p.1.2)) := by fun_prop
  have hau : Measurable (fun p : ((S n) × (Fin n → ℝ)) × ℝ => (p.1.1, p.2)) := by fun_prop
  have hF : Measurable (Function.uncurry F) :=
    (hf.comp hax).mul (((continuous_shiftedGaussianRadialWeight c).measurable.comp hau).ennreal_ofReal)
  have hFr : Measurable (fun z => ∫⁻ r in Ioi (0 : ℝ), F z r) :=
    hF.lintegral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))
  change _ = ∫⁻ z, (∫⁻ r in Ioi (0 : ℝ), F z r) / ENNReal.ofReal t
    ∂((σ n).prod (γ n))
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ hFr, lintegral_prod_symm' _ hFr]
  congr 1
  apply lintegral_congr
  intro y
  have hy : Measurable (fun x : E n => f (x, y)) := hf.comp (by fun_prop)
  refine (lintegral_gaussianPi_shifted_polar hn c hy).trans ?_
  apply lintegral_congr
  intro u
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r _
  exact mul_comm _ _

/-- Radius times the shifted Gaussian radial weight is uniformly bounded
over all positive rays from the given center. -/
lemma shiftedGaussianRadialWeight_mul_bounded {n : ℕ} (c : E n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : S n) r, 0 ≤ r →
      r * shiftedGaussianRadialWeight c u r ≤ M := by
  let K : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ n
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨M, hM, hb⟩ := shifted_radial_gaussian_weight_bounded c (n - 1 + 1)
  refine ⟨K * M, mul_nonneg hK hM, ?_⟩
  intro u r hr
  have hu : ‖(u : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  change r * (K * r ^ (n - 1) * Real.exp (-‖c + r • (u : E n)‖ ^ 2 / 2)) ≤ K * M
  calc
    _ = K * (r ^ (n - 1 + 1) * Real.exp (-‖c + r • (u : E n)‖ ^ 2 / 2)) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb u r hu hr) hK

/-- The total shifted Gaussian radial mass is uniformly bounded over
all positive rays from the given center. -/
lemma shiftedGaussianRadialWeight_mass_bounded {n : ℕ} (c : E n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : S n,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (shiftedGaussianRadialWeight c u r)) ≤
        ENNReal.ofReal M := by
  let K : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ n
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨M, hM, hb⟩ := shifted_radial_gaussian_mass_bounded c (n - 1)
  refine ⟨K * M, mul_nonneg hK hM, ?_⟩
  intro u
  have hu : ‖(u : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  change (∫⁻ r in Ioi (0 : ℝ),
    ENNReal.ofReal (K * r ^ (n - 1) * Real.exp (-‖c + r • (u : E n)‖ ^ 2 / 2))) ≤ _
  simp_rw [mul_assoc, ENNReal.ofReal_mul hK]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_left' (hb u hu) _


/-- The mean absolute value of a Euclidean linear functional on a standard
Gaussian is the scalar mean absolute Gaussian times its operator norm.
[OD14, §11.1, Gaussian linear projections]

**Proof sketch.** Apply the coordinate Gaussian projection formula to the
transported functional. Its coefficients are the coordinates of its Riesz
vector, whose Euclidean length is the functional's operator norm. -/
private lemma lintegral_abs_gaussianEuclideanLinearMap {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    (∫⁻ y : Fin n → ℝ, ENNReal.ofReal |L (WithLp.toLp 2 y)|
        ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure)) =
      ENNReal.ofReal (‖L‖ * (2 * standardGaussianPDF 0)) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  let L' := L.comp e.toContinuousLinearMap
  let z := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L
  have hL' (i : Fin n) : L' (Pi.single i 1) = z i := by
    change L (WithLp.toLp 2 (Pi.single i 1)) = z i
    rw [EuclideanSpace.toLp_single, ← InnerProductSpace.toDual_symm_apply]
    rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
  change (∫⁻ y : Fin n → ℝ, ENNReal.ofReal |L' y|
      ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure)) = _
  rw [lintegral_abs_gaussianLinearMap]
  simp_rw [hL']
  have hz : ‖z‖ = ‖L‖ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map L
  rw [← hz, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The Euclidean norm has finite expectation under the finite product
standard Gaussian law. [OD14, §11.1, Gaussian moments] -/
lemma integrable_gaussianPi_euclidean_norm {n : ℕ} :
    Integrable (fun y : Fin n → ℝ => ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖)
      (Measure.pi fun _ : Fin n => standardGaussianMeasure) := by
  let e := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm :
    (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n)).toContinuousLinearMap
  have hbase : Integrable (fun y : Fin n → ℝ => ‖y‖)
      (Measure.pi fun _ : Fin n => standardGaussianMeasure) := by
    simpa only [pow_one] using (integrable_gaussianPi_norm_pow (n := n) 1)
  change Integrable (fun y => ‖e y‖) _
  exact (hbase.const_mul ‖e‖).mono' e.continuous.norm.aestronglyMeasurable
    (.of_forall fun y => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact e.le_opNorm y)

/-- Averaging the absolute radial boundary velocity over the independent
Gaussian direction gives the Euclidean gradient length times the scalar
absolute Gaussian moment. [OD14, §11.4, Gaussian rotation surface area]

**Proof sketch.** Tonelli permits integrating first in the independent
direction. The absolute moment formula for a Euclidean linear functional
then gives its operator norm as the only direction-dependent factor. -/
lemma lintegral_gaussian_radial_velocity {n : ℕ} {p : (E n) → ℝ} (hp : Measurable p)
    {w : (S n) → ℝ → ℝ} (hw : Measurable (Function.uncurry w))
    (hwn : ∀ u r, 0 < r → 0 ≤ w u r) :
    (∫⁻ z : (S n) × (Fin n → ℝ),
      if 0 < p (z.1 : E n) then ENNReal.ofReal (w z.1 (p (z.1 : E n))⁻¹ *
        |(p (z.1 : E n))⁻¹ * fderiv ℝ p ((p (z.1 : E n))⁻¹ • (z.1 : E n))
          (WithLp.toLp 2 z.2)|) else 0 ∂((σ n).prod (γ n))) =
    (∫⁻ u : S n, if 0 < p (u : E n) then
      ENNReal.ofReal (w u (p (u : E n))⁻¹ *
        ‖fderiv ℝ p ((p (u : E n))⁻¹ • (u : E n))‖ / p (u : E n))
        else 0 ∂(σ n)) * ENNReal.ofReal (2 * standardGaussianPDF 0) := (by
  letI : IsProbabilityMeasure standardGaussianMeasure := by
    unfold standardGaussianMeasure
    infer_instance
  let R (u : S n) := (p (u : E n))⁻¹
  let L (u : S n) := fderiv ℝ p (R u • (u : E n))
  let v (y : Fin n → ℝ) : E n := WithLp.toLp 2 y
  let f (z : (S n) × (Fin n → ℝ)) := if 0 < p (z.1 : E n) then
    ENNReal.ofReal (w z.1 (R z.1) * |R z.1 * L z.1 (v z.2)|) else 0
  have hp' : Measurable (fun u : S n => p (u : E n)) := hp.comp measurable_subtype_coe
  have hR : Measurable R := hp'.inv
  have hL : Measurable L := (measurable_fderiv ℝ p).comp (hR.smul measurable_subtype_coe)
  have hv : Measurable v := (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm.measurable
  have hw' : Measurable (fun u : S n => w u (R u)) := hw.comp (measurable_id.prodMk hR)
  have hEval : Continuous (fun z : ((E n) →L[ℝ] ℝ) × (E n) => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hf : Measurable f := by
    apply Measurable.ite (measurableSet_lt measurable_const (hp'.comp measurable_fst))
    · apply ((hw'.comp measurable_fst).mul ?_).ennreal_ofReal
      exact ((hR.comp measurable_fst).mul
        (hEval.measurable.comp ((hL.comp measurable_fst).prodMk (hv.comp measurable_snd)))).abs
    · exact measurable_const
  change ∫⁻ z, f z ∂((σ n).prod (γ n)) = _
  rw [lintegral_prod _ hf.aemeasurable, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro u
  by_cases hu : 0 < p (u : E n)
  · have hr : 0 < R u := inv_pos.mpr hu
    have hwr : 0 ≤ w u (R u) := hwn u _ hr
    have hcoef : 0 ≤ w u (R u) * R u := mul_nonneg hwr hr.le
    simp only [f, if_pos hu, abs_mul, abs_of_pos hr, ← mul_assoc, ENNReal.ofReal_mul hcoef]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_abs_gaussianEuclideanLinearMap,
      ENNReal.ofReal_mul (norm_nonneg _), ← mul_assoc, ← ENNReal.ofReal_mul hcoef]
    congr 2
    dsimp only [R, L]
    ring
  · simp [f, hu]
)


end BooleanAnalysis.GaussianSpace.ConvexSurface
