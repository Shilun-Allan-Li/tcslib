/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceRelaxation.Polar
import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceRelaxation.RayCrossing
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Gauge
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Gaussian rotation crossings with local masks

## Main definitions

The full and masked crossing sets on a polar ray.

## Main results

The normalized Gaussian crossing limit for locally complete masks.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014. May 2021 arXiv edition, §11.4, equations (11.13)–(11.14).
-/

open Filter Set MeasureTheory Metric
open scoped Topology ENNReal
namespace BooleanAnalysis.GaussianSpace.ConvexSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positively homogeneous function has the same differential at every
positive multiple of a point of differentiability.

**Proof sketch.** Compose with inverse scaling and multiply the resulting
scalar function by the scale. The linear map factors cancel. -/
private lemma HasFDerivAt.posHomogeneous_smul {p : E → ℝ} {L : E →L[ℝ] ℝ} {x : E}
    (hx : HasFDerivAt p L x)
    (hhom : ∀ r : ℝ, 0 ≤ r → ∀ z : E, p (r • z) = r * p z)
    {r : ℝ} (hr : 0 < r) : HasFDerivAt p L (r • x) := by
  let S : E →L[ℝ] E := r⁻¹ • ContinuousLinearMap.id ℝ E
  have hS : S (r • x) = x := by simp [S, smul_smul, hr.ne']
  have haux : HasFDerivAt p L (S (r • x)) := by rw [hS]; exact hx
  have h := ((haux.comp (r • x) S.hasFDerivAt).const_smul r)
  have hL : r • (L.comp S) = L := by
    ext z
    simp [S, smul_smul, hr.ne']
  rw [hL] at h
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun z => by
    simp [Function.comp_def, S, hhom r⁻¹ (inv_nonneg.mpr hr.le), smul_eq_mul, hr.ne']

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Polar Fubini transfers almost-everywhere differentiability of a Lipschitz
positively homogeneous function to differentiability along almost all rays.

**Proof sketch.** Use the polar homeomorphism to choose a positive radius
of differentiability on almost every ray, and then transport the derivative
to every other positive radius by homogeneity. -/
lemma ae_hasFDerivAt_along_ray {p : E → ℝ} {K : NNReal} (hp : LipschitzWith K p)
    (hhom : ∀ r : ℝ, 0 ≤ r → ∀ z : E, p (r • z) = r * p z) :
    ∀ᵐ u : sphere (0 : E) 1 ∂μ.toSphere,
      ∃ L : E →L[ℝ] ℝ, ∀ r : ℝ, 0 < r → HasFDerivAt p L (r • (u : E)) := by
  let T := homeomorphUnitSphereProd E
  let ν := Measure.volumeIoiPow (Module.finrank ℝ E - 1)
  have hrestrict : ∀ᵐ x : E ∂μ.restrict ({0}ᶜ), DifferentiableAt ℝ p x :=
    ae_restrict_of_ae hp.ae_differentiableAt
  rw [← map_comap_subtype_coe (measurableSet_singleton _).compl,
    (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).ae_map_iff] at hrestrict
  have hprod : ∀ᵐ z : sphere (0 : E) 1 × Ioi (0 : ℝ) ∂μ.toSphere.prod ν,
      DifferentiableAt ℝ p (z.2.1 • (z.1 : E)) := by
    rw [← μ.measurePreserving_homeomorphUnitSphereProd.map_eq,
      T.measurableEmbedding.ae_map_iff]
    simpa only [← homeomorphUnitSphereProd_symm_apply_coe, T, Homeomorph.symm_apply_apply]
      using hrestrict
  have hν : ν ≠ 0 := by
    intro h
    have heq := Measure.volumeIoiPow_apply_Iio (Module.finrank ℝ E - 1) ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩
    change ν (Iio ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩) = _ at heq
    rw [h] at heq
    simp only [Measure.coe_zero, Pi.zero_apply, one_pow] at heq
    have hpos : 0 < (1 : ℝ) / (↑(Module.finrank ℝ E - 1) + 1) := by positivity
    exact (ENNReal.ofReal_pos.mpr hpos).ne' heq.symm
  letI : NeZero ν := ⟨hν⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hprod] with u hu
  obtain ⟨r, hr⟩ := hu.exists
  refine ⟨fderiv ℝ p (r.1 • (u : E)), fun t ht => ?_⟩
  have h := HasFDerivAt.posHomogeneous_smul hr.hasFDerivAt hhom (div_pos ht r.2)
  rwa [smul_smul, div_mul_cancel₀ _ r.2.ne'] at h

end BooleanAnalysis.GaussianSpace.ConvexSurface

open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace BooleanAnalysis.GaussianSpace.ConvexSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma one_sub_cos_le {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    1 - Real.cos θ ≤ θ := by
  have hhalf := (Real.abs_sin_le_abs (x := θ / 2)).trans_eq (abs_of_nonneg (by positivity))
  have hsq := sq_le_sq.mpr (hhalf.trans (le_abs_self _))
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    calc
      _ = Real.cos (2 * (θ / 2)) := by ring_nf
      _ = _ := by
        rw [Real.cos_two_mul']
        nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hcos]
  nlinarith [sq_abs (Real.sin (θ / 2)), mul_nonneg hθ (sub_nonneg.mpr hθ₁)]

/-- The translational part of the rotation is bounded in norm by the angle
times the sum of the norms of its center and independent endpoint. -/
private lemma norm_rotation_offset_le (c y : E) {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ‖(Real.cos θ - 1) • c + Real.sin θ • y‖ ≤ θ * (‖c‖ + ‖y‖) := by
  have hs := (Real.abs_sin_le_abs (x := θ)).trans_eq (abs_of_nonneg hθ)
  have hc : |Real.cos θ - 1| ≤ θ := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    simpa only [neg_sub] using one_sub_cos_le hθ hθ₁
  calc
    _ ≤ ‖(Real.cos θ - 1) • c‖ + ‖Real.sin θ • y‖ := norm_add_le _ _
    _ ≤ _ := by
      simp only [norm_smul, Real.norm_eq_abs, mul_add]
      gcongr

/-- A crossing of the unit sublevel on a ray can occur only near the radius
where the unrotated ray reaches level one.

**Proof sketch.** Separate the rotation into radial scaling and a translation.
Lipschitz continuity bounds the change caused by the translation. On either
side of the original radius, a crossing then bounds the difference from
level one by the translation error plus the cosine scaling error. -/
lemma radial_crossing_localization {p : E → ℝ} {K : NNReal}
    (hp : LipschitzWith K p)
    (hhom : ∀ a : ℝ, 0 ≤ a → ∀ z : E, p (a • z) = a * p z)
    (c u y : E) {r R θ : ℝ} (hr : 0 ≤ r) (hR : 0 < R)
    (hlevel : R * p u = 1) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hcos : 1 / 2 ≤ Real.cos θ)
    (hcross : ¬ (p (r • u) ≤ 1 ↔
      p (Real.cos θ • (c + r • u) + Real.sin θ • y - c) ≤ 1)) :
    |r - R| ≤ 2 * R * (θ * (1 + (K : ℝ) * (‖c‖ + ‖y‖))) := by
  let a := (K : ℝ) * (‖c‖ + ‖y‖)
  let b := Real.cos θ
  let q := p (b • (c + r • u) + Real.sin θ • y - c)
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hb₁ : b ≤ 1 := Real.cos_le_one _
  have hapos : 0 ≤ a := by dsimp [a]; positivity
  have hnorm : ‖(b * r) • u + ((b - 1) • c + Real.sin θ • y) - (b * r) • u‖ ≤
      θ * (‖c‖ + ‖y‖) := by
    rw [add_sub_cancel_left]
    exact norm_rotation_offset_le c y hθ hθ₁
  have hw : b • (c + r • u) + Real.sin θ • y - c =
      (b * r) • u + ((b - 1) • c + Real.sin θ • y) := by
    rw [smul_add, mul_smul, sub_smul, one_smul]
    abel
  have hpu : p u = R⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hR.ne').mpr
    simpa [mul_comm] using hlevel
  have hclose : |q - b * (r / R)| ≤ θ * a := by
    have h := hp.dist_le_mul ((b * r) • u + ((b - 1) • c + Real.sin θ • y)) ((b * r) • u)
    rw [Real.dist_eq, ← hw, hhom _ (mul_nonneg hb hr) u, hpu, dist_eq_norm, hw] at h
    calc
      _ = |q - (b * r) * R⁻¹| := by rw [div_eq_mul_inv, mul_assoc]
      _ ≤ (K : ℝ) * ‖(b * r) • u + ((b - 1) • c + Real.sin θ • y) - (b * r) • u‖ := by
        simpa only [q, hw] using h
      _ ≤ θ * a := by dsimp [a]; rw [mul_left_comm θ]; gcongr
  have hbθ : 1 - b ≤ θ := one_sub_cos_le hθ hθ₁
  have hbhalf : 1 / 2 ≤ b := hcos
  rw [hhom _ hr, hpu, ← div_eq_mul_inv] at hcross
  have hrdiv : 0 ≤ r / R := div_nonneg hr hR.le
  have hq := abs_le.mp hclose
  by_cases hle : r / R ≤ 1
  · have hgt : 1 < q := lt_of_not_ge (fun h => hcross ⟨fun _ => h, fun _ => hle⟩)
    have hdown : 1 - r / R ≤ θ * a := by
      have hbr := mul_le_of_le_one_left hrdiv hb₁
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr (by simpa using (div_le_iff₀ hR).mp hle))]
    have hh := mul_le_mul_of_nonneg_right hdown hR.le
    rw [sub_mul, div_mul_cancel₀ _ hR.ne', one_mul] at hh
    dsimp [a] at hh hapos ⊢
    nlinarith only [hh, mul_nonneg hθ hapos, mul_nonneg hθ hR.le,
      mul_nonneg (mul_nonneg hθ hapos) hR.le]
  · have hqle : q ≤ 1 := le_of_not_gt (fun h => hcross ⟨fun h' => (hle h').elim, fun h' => (h.not_ge h').elim⟩)
    have hge : 1 ≤ r / R := (le_of_not_ge hle)
    have hup : r / R - 1 ≤ 2 * (θ * (1 + a)) := by
      have hbig := mul_le_mul_of_nonneg_right hbhalf (sub_nonneg.mpr hge)
      nlinarith only [hbig, hq.1, hqle, hbθ]
    rw [abs_of_nonneg (sub_nonneg.mpr (by
      have := (le_div_iff₀ hR).mp hge
      simpa using this))]
    have hh := mul_le_mul_of_nonneg_right hup hR.le
    rw [sub_mul, div_mul_cancel₀ _ hR.ne', one_mul] at hh
    linear_combination hh

/-- If the unrotated ray stays below level one for every radius, a crossing
requires the angular displacement of the center to be large.

**Proof sketch.** Homogeneity keeps the radially scaled endpoint at gauge
zero. The small translation cannot raise the gauge past one. -/
lemma no_radial_crossing_of_gauge_zero {p : E → ℝ} {K : NNReal}
    (hp : LipschitzWith K p)
    (hhom : ∀ a : ℝ, 0 ≤ a → ∀ z : E, p (a • z) = a * p z)
    (c u y : E) {r θ : ℝ} (hr : 0 ≤ r) (hu : p u = 0) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hcos : 0 ≤ Real.cos θ) (hsmall : θ * ((K : ℝ) * (‖c‖ + ‖y‖)) ≤ 1) :
    (p (r • u) ≤ 1 ↔
      p (Real.cos θ • (c + r • u) + Real.sin θ • y - c) ≤ 1) := by
  let b := Real.cos θ
  let z := (b * r) • u
  let a := (b - 1) • c + Real.sin θ • y
  have hpz : p z = 0 := by rw [show z = (b * r) • u from rfl, hhom _ (mul_nonneg hcos hr),
    hu, mul_zero]
  have hw : b • (c + r • u) + Real.sin θ • y - c = z + a := by
    dsimp [z, a]
    rw [smul_add, mul_smul, sub_smul, one_smul]
    abel
  have h := hp.dist_le_mul (z + a) z
  rw [Real.dist_eq, hpz, sub_zero, dist_eq_norm, add_sub_cancel_left] at h
  rw [hhom _ hr, hu, mul_zero, iff_true_intro (zero_le_one : (0 : ℝ) ≤ 1), true_iff, hw]
  calc
    p (z + a) ≤ |p (z + a)| := le_abs_self _
    _ ≤ (K : ℝ) * ‖a‖ := h
    _ ≤ θ * ((K : ℝ) * (‖c‖ + ‖y‖)) := by
      rw [mul_left_comm θ]
      gcongr
      exact norm_rotation_offset_le c y hθ hθ₁
    _ ≤ 1 := hsmall

/-- A normalized radial mass supported within a band of relative width
proportional to the angle is bounded uniformly in its central radius.

**Proof sketch.** For small relative width, every radius in the band exceeds
half the central radius. Bound the density by a multiple of the reciprocal
central radius and multiply by the band's width. For a larger width, divide
the total radial mass by the lower bound on the angle. -/
private lemma normalized_radial_mass_le {w : ℝ → ℝ} {B θ L M N : ℝ} {s : Set ℝ}
    (hθ : 0 < θ) (hB : 0 ≤ B) (hsub : s ⊆ Ioi 0)
    (hnonneg : ∀ r > 0, 0 ≤ w r) (hN : 0 ≤ N) (hM : 0 ≤ M)
    (htotal : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (w r)) ≤ ENNReal.ofReal M)
    (hweight : ∀ r > 0, r * w r ≤ N)
    (hband : θ * B ≤ 1 / 4 → s ⊆ Icc (L - 2 * L * (θ * B)) (L + 2 * L * (θ * B)))
    (hL : 0 < L) :
    (∫⁻ r in s, ENNReal.ofReal (w r)) / ENNReal.ofReal θ ≤
      ENNReal.ofReal (max (8 * N) (4 * M) * B) := by
  by_cases hsmall : θ * B ≤ 1 / 4
  · let a := L - 2 * L * (θ * B)
    let b := L + 2 * L * (θ * B)
    have ha : L / 2 ≤ a := by
      dsimp [a]
      nlinarith only [mul_le_mul_of_nonneg_left hsmall hL.le]
    have hconst : ∀ r ∈ Icc a b, w r ≤ 2 * N / L := by
      intro r hr
      have hlow := ha.trans hr.1
      have hpos : 0 < r := (half_pos hL).trans_le hlow
      apply (le_div_iff₀ hL).mpr
      nlinarith only [hweight r hpos, mul_le_mul_of_nonneg_right hlow (hnonneg r hpos)]
    have hmass :
        (∫⁻ r in s, ENNReal.ofReal (w r)) ≤ ENNReal.ofReal ((8 * N * B) * θ) := calc
      _ ≤ ∫⁻ r in Icc a b, ENNReal.ofReal (w r) := lintegral_mono_set (hband hsmall)
      _ ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal (2 * N / L) :=
        setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun r hr =>
          ENNReal.ofReal_le_ofReal (hconst r hr))
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [a, b]
        field_simp
        ring
    calc
      _ ≤ ENNReal.ofReal ((8 * N * B) * θ) / ENNReal.ofReal θ :=
        ENNReal.div_le_div_right hmass _
      _ = ENNReal.ofReal (8 * N * B) := by
        rw [← ENNReal.ofReal_div_of_pos hθ, mul_div_cancel_right₀ _ hθ.ne']
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
  · have hm : (∫⁻ r in s, ENNReal.ofReal (w r)) ≤ ENNReal.ofReal M :=
      (lintegral_mono_set hsub).trans htotal
    calc
      _ ≤ ENNReal.ofReal M / ENNReal.ofReal θ := ENNReal.div_le_div_right hm _
      _ ≤ ENNReal.ofReal (4 * M * B) := by
        rw [← ENNReal.ofReal_div_of_pos hθ]
        refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hθ).mpr ?_)
        have h := mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) hM
        nlinarith only [h]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)

end BooleanAnalysis.GaussianSpace.ConvexSurface

open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology

namespace BooleanAnalysis.GaussianSpace.ConvexSurface

open ThresholdFunctions

local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
local notation "V" n:arg => Fin n → ℝ
local notation "S" n:arg => sphere (0 : E n) 1
local notation "γ" => Measure.pi (fun _ : Fin _ => standardGaussianMeasure)
local notation "σ" => Measure.toSphere (volume : Measure (E _))

/-- The radial section of the masked crossing event at a fixed angle,
unit direction and independent Gaussian endpoint. -/
def crossingSection {n : ℕ} (G : ℝ → Set (E n × V n)) (c : E n)
    (θ : ℝ) (z : S n × V n) : Set ℝ :=
  {r | 0 < r ∧ (c + r • (z.1 : E n), z.2) ∈ G θ}

/-- A positive radius belongs to a masked crossing section exactly when its
point and the independent endpoint belong to the mask. -/
lemma crossingSection_iff {n : ℕ} {G : ℝ → Set (E n × V n)} {c : E n} {t r : ℝ}
    {z : S n × V n} :
    r ∈ crossingSection G c t z ↔ 0 < r ∧ (c + r • (z.1 : E n), z.2) ∈ G t := Iff.rfl

/-- The masked crossing mass along a ray, divided by the rotation angle. -/
private noncomputable def crossingRadialMass {n : ℕ} (G : ℝ → Set (E n × V n)) (c : E n)
    (w : S n → ℝ → ℝ) (θ : ℝ) (z : S n × V n) : ℝ≥0∞ :=
  (∫⁻ r in crossingSection G c θ z, ENNReal.ofReal (w z.1 r)) / ENNReal.ofReal θ

private lemma measurable_crossingRadialMass {n : ℕ} {G : ℝ → Set (E n × V n)} {c : E n}
    {w : S n → ℝ → ℝ} {θ : ℝ} (hw : Measurable (Function.uncurry w))
    (hG : MeasurableSet (G θ)) : Measurable (crossingRadialMass G c w θ) := by
  let F : (S n × V n) × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (w z.1.1 z.2)
  let A : Set ((S n × V n) × ℝ) := {z | z.2 ∈ crossingSection G c θ z.1}
  have hA : MeasurableSet A :=
    (measurableSet_Ioi.preimage measurable_snd).inter (hG.preimage (by fun_prop))
  have hF : Measurable F :=
    (hw.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  refine Measurable.div_const ?_ _
  convert (hF.indicator hA).lintegral_prod_right' (ν := volume) using 1
  funext z
  rw [← lintegral_indicator (s := crossingSection G c θ z)
    (hA.preimage (measurable_const.prodMk measurable_id))]
  rfl

/-- The full crossing on a ray for a positively homogeneous gauge. -/
def onRayCrossing {n : ℕ} (p : E n → ℝ) (c : E n) (θ : ℝ) (z : S n × V n) : Set ℝ :=
  {r | ¬ (p (r • (z.1 : E n)) ≤ 1 ↔ p (Real.cos θ • (c + r • (z.1 : E n)) +
    Real.sin θ • (WithLp.toLp 2 z.2 : E n) - c) ≤ 1)}

/-- The two endpoint gauge sublevel tests characterize membership in the
full radial crossing. -/
lemma onRayCrossing_iff {n : ℕ} {p : E n → ℝ} {c : E n} {t r : ℝ}
    {z : S n × V n} :
    r ∈ onRayCrossing p c t z ↔
      ¬ (p (r • (z.1 : E n)) ≤ 1 ↔ p (Real.cos t • (c + r • (z.1 : E n)) +
        Real.sin t • (WithLp.toLp 2 z.2 : E n) - c) ≤ 1) := Iff.rfl

/-- The normalized crossing mass is dominated by an affine function of the
independent endpoint norm.

**Proof sketch.** Use radial localization and the two radial weight bounds
when the ray reaches the boundary. For a vanishing gauge, short angles give
no crossing and the total mass controls the remaining angles. -/
private lemma crossingRadialMass_le {n : ℕ} {G : ℝ → Set (E n × V n)} {c : E n}
    {w : S n → ℝ → ℝ} {p : E n → ℝ} {K : ℝ≥0} (hK : LipschitzWith K p)
    (hpos : ∀ z, 0 ≤ p z)
    (hhom : ∀ (r : ℝ), 0 ≤ r → ∀ z, p (r • z) = r * p z)
    {N M : ℝ} (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hnonneg : ∀ u r, 0 < r → 0 ≤ w u r)
    (hw : ∀ u r, 0 < r → r * w u r ≤ N)
    (htotal : ∀ u, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (w u r)) ≤ ENNReal.ofReal M)
    {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hcos : 1 / 2 ≤ Real.cos θ)
    (z : S n × V n) (hsub : crossingSection G c θ z ⊆ onRayCrossing p c θ z) :
    crossingRadialMass G c w θ z ≤
      ENNReal.ofReal (max (8 * N) (4 * M) *
        (1 + (K : ℝ) * (‖c‖ + ‖(WithLp.toLp 2 z.2 : E n)‖))) := by
  let s := crossingSection G c θ z
  let B := 1 + (K : ℝ) * (‖c‖ + ‖(WithLp.toLp 2 z.2 : E n)‖)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hIoi : s ⊆ Ioi 0 := fun _ h => h.1
  change (∫⁻ r in s, ENNReal.ofReal (w z.1 r)) / ENNReal.ofReal θ ≤
    ENNReal.ofReal (max (8 * N) (4 * M) * B)
  by_cases hu : 0 < p z.1
  · let R := (p z.1)⁻¹
    have hR := inv_pos.mpr hu
    have hRu : R * p z.1 = 1 := inv_mul_cancel₀ hu.ne'
    refine normalized_radial_mass_le hθ hB hIoi (hnonneg z.1) hN hM (htotal z.1)
      (hw z.1) (L := R) (fun _ r hr => ?_) hR
    have h := abs_le.mp (radial_crossing_localization hK hhom c (z.1 : E n)
      (WithLp.toLp 2 z.2) (hIoi hr).le hR hRu hθ.le hθ₁ hcos (hsub hr))
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  · by_cases hsmall : θ * B ≤ 1 / 4
    · have hz : p z.1 = 0 := le_antisymm (le_of_not_gt hu) (hpos z.1)
      have hsem : s = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun r hr => hsub hr ?_
        refine no_radial_crossing_of_gauge_zero hK hhom c (z.1 : E n)
          (WithLp.toLp 2 z.2) (hIoi hr).le hz hθ.le hθ₁ (by linarith) ?_
        dsimp [B] at hsmall
        nlinarith only [hsmall, hθ.le]
      simp [hsem]
    · calc
        _ ≤ ENNReal.ofReal M / ENNReal.ofReal θ :=
          ENNReal.div_le_div_right ((lintegral_mono_set hIoi).trans (htotal z.1)) _
        _ ≤ ENNReal.ofReal (4 * M * B) := by
          rw [← ENNReal.ofReal_div_of_pos hθ]
          refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hθ).mpr ?_)
          have h := mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) hM
          nlinarith only [h]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)

private local instance maskedCrossingGaussianProbability : IsProbabilityMeasure standardGaussianMeasure :=
  standardGaussianMeasure_eq ▸ inferInstance

/-- The angular and Gaussian integral of locally complete crossing masks has
the radial boundary limit averaged over independent directions.

**Proof sketch.** A fixed ray has the one-dimensional moving-endpoint limit.
The Lipschitz bound confines its crossings to a band of controlled relative
width. Combine the radial weight bound with the total radial mass bound to
dominate the normalized crossings by an integrable affine function of the
Gaussian direction norm. Apply dominated convergence over the pair. -/
private lemma tendsto_lintegral_crossingRadialMass {n : ℕ} {G : ℝ → Set (E n × V n)} {c : E n}
    {w : S n → ℝ → ℝ} {C : Set (E n)} {K : ℝ≥0} (hC : Convex ℝ C) (h0 : C ∈ 𝓝 0)
    (hK : LipschitzWith K (gauge C)) {N M : ℝ} (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hw : Measurable (Function.uncurry w)) (hwc : ∀ u, Continuous (w u))
    (hwn : ∀ u r, 0 < r → 0 ≤ w u r) (hwB : ∀ u r, 0 < r → r * w u r ≤ N)
    (hwT : ∀ u, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (w u r)) ≤ ENNReal.ofReal M)
    (hG : ∀ θ, MeasurableSet (G θ))
    (hsub : ∀ θ z, crossingSection G c θ z ⊆ onRayCrossing (gauge C) c θ z)
    (hcomp : ∀ z, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ r > 0,
      r ∈ crossingSection G c θ z ↔ r ∈ onRayCrossing (gauge C) c θ z) :
    Tendsto (fun θ => ∫⁻ z : S n × V n, crossingRadialMass G c w θ z ∂(σ).prod γ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫⁻ z : S n × V n, if 0 < gauge C z.1 then ENNReal.ofReal
        (w z.1 (gauge C z.1)⁻¹ *
          |(gauge C z.1)⁻¹ * fderiv ℝ (gauge C) ((gauge C z.1)⁻¹ • (z.1 : E n))
            (WithLp.toLp 2 z.2)|) else 0 ∂(σ).prod γ)) := by
  let B (y : V n) := max (8 * N) (4 * M) *
    (1 + (K : ℝ) * (‖c‖ + ‖(WithLp.toLp 2 y : E n)‖))
  have hBn : ∀ y, 0 ≤ B y := by
    intro y
    exact mul_nonneg ((by positivity : 0 ≤ 8 * N).trans (le_max_left _ _)) (by positivity)
  have hBI : Integrable B (γ : Measure (V n)) := by
    exact ((integrable_const 1).add (((integrable_const ‖c‖).add
      integrable_gaussianPi_euclidean_norm).const_mul (K : ℝ))).const_mul _
  have hfinite : (∫⁻ z : S n × V n, ENNReal.ofReal (B z.2) ∂(σ).prod γ) ≠ ∞ := by
    rw [lintegral_prod _ (by dsimp [B]; fun_prop)]
    change (∫⁻ _ : S n, (∫⁻ y, ENNReal.ofReal (B y) ∂γ) ∂σ) ≠ ∞
    rw [lintegral_const, ← ofReal_integral_eq_lintegral_ofReal hBI (Eventually.of_forall hBn)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hhom (r : ℝ) (hr : 0 ≤ r) (z : E n) : gauge C (r • z) = r * gauge C z := by
    rw [gauge_smul_of_nonneg hr, smul_eq_mul]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun z : S n × V n => ENNReal.ofReal (B z.2))
    (Eventually.of_forall fun θ => measurable_crossingRadialMass hw (hG θ)) ?_ hfinite ?_
  · have ht : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < 1 := Filter.Eventually.mono (show ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Ioo 0 1 from
      Ioo_mem_nhdsGT zero_lt_one) fun _ h => h.2
    have hc : ∀ᶠ θ : ℝ in 𝓝[>] 0, 1 / 2 < Real.cos θ :=
      (Real.continuous_cos.continuousAt.eventually_const_lt (by rw [Real.cos_zero]; norm_num))
        |>.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, ht, hc] with θ hθ ht hc
    exact Eventually.of_forall fun z => crossingRadialMass_le hK (gauge_nonneg (s := C))
      hhom hN hM hwn hwB hwT (mem_Ioi.mp hθ) ht.le hc.le z (hsub θ z)
  · have hae := ae_hasFDerivAt_along_ray (μ := (volume : Measure (E n))) hK hhom
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae] with z hz
    obtain ⟨L, hL⟩ := hz
    have hunit : Convex ℝ {x | gauge C x ≤ 1} := by
      rw [show {x | gauge C x ≤ 1} = closure C from Set.ext fun _ => gauge_le_one_iff_mem_closure hC h0]
      exact hC.closure
    have hpoint := tendsto_lintegral_gauge_rotation_crossing_div hK.continuous
      (gauge_nonneg (s := C)) (gauge_zero (s := C)) hunit
      (gauge_add_le hC (absorbent_nhds_zero h0)) hhom c (z.1 : E n) (WithLp.toLp 2 z.2)
      (hwc z.1) (hwn z.1) (fun hp => (hL _ (inv_pos.mpr hp)).differentiableAt)
    have hm := tendsto_lintegral_radial_mass_congr (hcomp z) hpoint
    refine hm.congr' (Eventually.of_forall fun θ => ?_)
    unfold crossingRadialMass
    rw [lintegral_indicator, Measure.restrict_restrict_of_subset (show crossingSection G c θ z ⊆
      Ioi 0 from fun _ h => h.1)]
    exact measurableSet_Ioi.inter ((hG θ).preimage (by fun_prop))

/-- The normalized Gaussian mass of a locally complete crossing mask converges
to the angular boundary integral of the centered convex set.
[OD14, §11.4, equation (11.14)]

**Proof sketch.** Use shifted polar coordinates to integrate the crossing mass
of each ray. Dominated convergence passes to the pointwise radial limit. The
absolute Gaussian moment of the gauge derivative gives the angular integrand,
with its normalization canceled by the scalar rotation prefactor. -/
lemma tendsto_gaussian_crossing_mask {n : ℕ} (hn : 0 < n) (c : E n)
    {K : Set (E n)} {L : ℝ≥0} (hKv : Convex ℝ K) (hKn : K ∈ 𝓝 0)
    (hL : LipschitzWith L (gauge K)) {G : ℝ → Set (E n × V n)}
    (hG : ∀ t, MeasurableSet (G t))
    (hGsub : ∀ t z, crossingSection G c t z ⊆ onRayCrossing (gauge K) c t z)
    (hcomp : ∀ z, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ r > 0,
      r ∈ crossingSection G c t z ↔ r ∈ onRayCrossing (gauge K) c t z) :
    Tendsto (fun t => ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
      (((γ).prod γ) {z : V n × V n | (WithLp.toLp 2 z.1, z.2) ∈ G t} /
        ENNReal.ofReal t)) (𝓝[>] 0)
      (𝓝 (∫⁻ u : S n, if 0 < gauge K (u : E n) then
        ENNReal.ofReal (shiftedGaussianRadialWeight c u (gauge K (u : E n))⁻¹ *
          ‖fderiv ℝ (gauge K) ((gauge K (u : E n))⁻¹ • (u : E n))‖ / gauge K (u : E n))
        else 0 ∂(volume : Measure (E n)).toSphere)) := (by
  let w := shiftedGaussianRadialWeight c
  obtain ⟨N, hN, hwN⟩ := shiftedGaussianRadialWeight_mul_bounded c
  obtain ⟨M, hM, hwM⟩ := shiftedGaussianRadialWeight_mass_bounded c
  have hwc := continuous_shiftedGaussianRadialWeight c
  have hw₀ (u : S n) (r : ℝ) (hr : 0 < r) : 0 ≤ w u r :=
    shiftedGaussianRadialWeight_nonneg c u hr.le
  have hwm : Measurable (Function.uncurry w) := hwc.measurable
  have hlim := tendsto_lintegral_crossingRadialMass (w := w) hKv hKn hL hN hM hwm
    (fun _ => hwc.comp (continuous_const.prodMk continuous_id)) hw₀
    (fun u r hr => hwN u r hr.le) hwM hG hGsub hcomp
  rw [lintegral_gaussian_radial_velocity (w := w) (hL.continuous.measurable) hwm hw₀] at hlim
  let a := ENNReal.ofReal (Real.sqrt (Real.pi / 2))
  have hmoment : a * ENNReal.ofReal (2 * standardGaussianPDF 0) = 1 := by
    rw [show a = _ from rfl, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      gaussian_surface_normalization, ENNReal.ofReal_one]
  have hnorm := ((ENNReal.continuous_const_mul (a := a) ENNReal.ofReal_ne_top).tendsto _).comp hlim
  rw [← mul_left_comm, hmoment, mul_one] at hnorm
  refine hnorm.congr fun t => ?_
  change a * (∫⁻ z : S n × V n, crossingRadialMass G c w t z
    ∂((volume : Measure (E n)).toSphere).prod γ) = _
  rw [gaussianPi_prod_mask_div_eq_shifted_polar hn c (hG t)]
  congr 1
  apply lintegral_congr
  intro z
  unfold crossingRadialMass
  have hsec : MeasurableSet (crossingSection G c t z) :=
    measurableSet_Ioi.inter ((hG t).preimage
      (show Measurable (fun r : ℝ => (c + r • (z.1 : E n), z.2)) by fun_prop))
  rw [← lintegral_indicator hsec, ← lintegral_indicator measurableSet_Ioi]
  congr 1
  apply lintegral_congr
  intro r
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hr]
    by_cases hz : (c + r • (z.1 : E n), z.2) ∈ G t
    · rw [indicator_of_mem hz, indicator_of_mem (show r ∈ crossingSection G c t z from ⟨hr, hz⟩),
        Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hz,
        indicator_of_notMem (show r ∉ crossingSection G c t z from fun h => hz h.2), zero_mul]
  · rw [indicator_of_notMem hr,
      indicator_of_notMem (show r ∉ crossingSection G c t z from fun h => hr h.1)]
)

end BooleanAnalysis.GaussianSpace.ConvexSurface
