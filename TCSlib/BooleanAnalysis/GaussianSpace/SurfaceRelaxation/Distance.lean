/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# First-order distance and radial mass near a convex frontier

## Main definitions

This file uses the convex gauge and the metric distance to its unit level set.

## Main results

* A differentiable gauge gives a first-order radial distance formula.
* Radial localization and the distance slope determine the weighted mass of a shrinking tube.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.4, equations (11.13)–(11.14).
-/

open Filter Set Metric MeasureTheory Asymptotics
open scoped Topology NNReal ENNReal

namespace BooleanAnalysis.GaussianSpace.ConvexSurface

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [ProperSpace E] {g : E → ℝ} {b u : E} {L : E →L[ℝ] ℝ}

/-- A nonzero real linear functional on a Hilbert space attains its norm on a unit vector. -/
private lemma exists_unit_normal (hL : L ≠ 0) :
    ∃ w : E, ‖w‖ = 1 ∧ L w = ‖L‖ := by
  let a : E := (InnerProductSpace.toDual ℝ E).symm L
  have ha : ‖a‖ = ‖L‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map L
  have ha' : ‖a‖ ≠ 0 := ha.trans_ne (norm_ne_zero_iff.mpr hL)
  refine ⟨‖a‖⁻¹ • a, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ ha']
  · rw [map_smul, smul_eq_mul]
    change ‖a‖⁻¹ * L a = ‖L‖
    rw [← InnerProductSpace.toDual_symm_apply, ← ha, real_inner_self_eq_norm_sq]
    change ‖a‖⁻¹ * ‖a‖ ^ 2 = ‖a‖
    field_simp

/-- A nearby level point has negligible displacement in the normal direction, which gives a
lower bound on the distance from a point on a ray.

**Proof sketch.** A nearest level point is at most twice as far from the base point as
the ray point is. Its linear displacement is bounded by the differentiability error,
so the ray point's linear displacement controls the distance between the two points. -/
private lemma eventually_le_level_infDist (hg : Continuous g) (hd : HasFDerivAt g L b)
    (hL : L ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      |L u| / ‖L‖ - ε ≤ infDist (b + t • u) {z | g z = g b} / t := by
  let S : Set E := {z | g z = g b}
  have hS : IsClosed S := isClosed_eq hg continuous_const
  have hb : b ∈ S := rfl
  have hLn : 0 < ‖L‖ := norm_pos_iff.mpr hL
  let η : ℝ := ε * ‖L‖ / (2 * ‖u‖ + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).bound hη)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * t * ‖u‖ < r := by
    apply (ContinuousAt.eventually_lt (x₀ := (0 : ℝ)) (f := fun t : ℝ => 2 * t * ‖u‖)
      (g := fun _ => r) (by fun_prop) continuousAt_const (by simpa using hr)).filter_mono
    exact nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with t ht htr
  have ht' : 0 < t := ht
  let x : E := b + t • u
  obtain ⟨q, hq, hdist⟩ := exists_mem_closure_infDist_eq_dist ⟨b, hb⟩ x
  rw [hS.closure_eq] at hq
  have hxb : dist x b = t * ‖u‖ := by
    simp [x, dist_eq_norm, norm_smul, Real.norm_of_nonneg ht'.le]
  have hqx : dist x q ≤ t * ‖u‖ :=
    hdist ▸ hxb ▸ infDist_le_dist_of_mem (x := x) hb
  have hqb : ‖q - b‖ ≤ 2 * t * ‖u‖ := by
    rw [← dist_eq_norm, dist_comm q b]
    calc
      dist b q ≤ dist b x + dist x q := dist_triangle _ _ _
      _ ≤ 2 * t * ‖u‖ := by rw [dist_comm b x, hxb]; linarith
  have he := hball (show q - b ∈ ball 0 r by simpa [mem_ball, dist_zero_right] using hqb.trans_lt htr)
  change ‖g (b + (q - b)) - g b - L (q - b)‖ ≤ η * ‖q - b‖ at he
  have he' : |L (q - b)| ≤ η * (2 * t * ‖u‖) := by
    rw [show b + (q - b) = q by abel, show g q = g b from hq, sub_self, zero_sub,
      norm_neg, Real.norm_eq_abs] at he
    exact he.trans (mul_le_mul_of_nonneg_left hqb hη.le)
  have hsplit : t * L u = L (x - q) + L (q - b) := by
    rw [← map_add, show x - q + (q - b) = t • u by dsimp [x]; abel, map_smul, smul_eq_mul]
  have ha := abs_add_le (L (x - q)) (L (q - b))
  rw [← hsplit, abs_mul, abs_of_pos ht'] at ha
  have hnorm : |L (x - q)| ≤ ‖L‖ * dist x q := by
    simpa only [Real.norm_eq_abs, dist_eq_norm] using L.le_opNorm (x - q)
  have herr : η * (2 * t * ‖u‖) ≤ ε * ‖L‖ * t := by
    rw [show η * (2 * t * ‖u‖) = η * (2 * ‖u‖) * t by ring]
    apply mul_le_mul_of_nonneg_right _ ht'.le
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * ‖u‖ + 1)]
    nlinarith [mul_nonneg hε.le hLn.le]
  change |L u| / ‖L‖ - ε ≤ infDist x S / t
  rw [hdist, le_div_iff₀ ht']
  have hcancel : (|L u| / ‖L‖) * ‖L‖ = |L u| := div_mul_cancel₀ _ hLn.ne'
  apply (mul_le_mul_iff_left₀ hLn).mp
  calc
    (|L u| / ‖L‖ - ε) * t * ‖L‖ = t * |L u| - ε * ‖L‖ * t := by
      linear_combination t * hcancel
    _ ≤ dist x q * ‖L‖ := by linarith only [ha, hnorm, he', herr]

/-- A coordinate in the normal direction with sufficiently small positive or negative
offset places the two endpoints on opposite sides of the level set.

**Proof sketch.** Subtract the normal projection from the ray direction to obtain a
tangent direction. Perturb it by small positive and negative multiples of a unit normal.
The first-order changes have opposite signs, so the intermediate value theorem produces
a level point close to the predicted projection. -/
private lemma eventually_le_level_infDist_upper (hg : Continuous g)
    (hd : HasFDerivAt g L b) (hL : L ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      infDist (b + t • u) {z | g z = g b} / t ≤ |L u| / ‖L‖ + ε := by
  obtain ⟨w, hwn, hw⟩ := exists_unit_normal hL
  have hLn : 0 < ‖L‖ := norm_pos_iff.mpr hL
  let c := L u / ‖L‖
  let v := u - c • w
  have hv : L v = 0 := by
    simp [v, map_sub, map_smul, hw, c, div_mul_cancel₀ _ hLn.ne']
  have hsign (s : ℝ) : Tendsto
      (fun t : ℝ => (g (b + t • (v + s • w)) - g b) / t) (𝓝[>] 0) (𝓝 (s * ‖L‖)) := by
    have hcurve : HasDerivAt (fun t : ℝ => b + t • (v + s • w)) (v + s • w) 0 :=
      by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v + s • w)).const_add b
    have h := (hd.comp_hasDerivAt_of_eq 0 hcurve (by simp)).tendsto_slope_zero_right
    simpa [hv, hw, slope_def_field, div_eq_inv_mul, Function.comp_def] using h
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (g (b + t • (v + ε • w)) - g b) / t :=
    (hsign ε).eventually (lt_mem_nhds (mul_pos hε hLn))
  have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, (g (b + t • (v + (-ε) • w)) - g b) / t < 0 :=
    (hsign (-ε)).eventually (gt_mem_nhds (mul_neg_of_neg_of_pos (neg_neg_of_pos hε) hLn))
  filter_upwards [self_mem_nhdsWithin, hpos, hneg] with t ht hu hl
  have ht' : 0 < t := ht
  let F (s : ℝ) := g (b + t • (v + s • w))
  obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc (a := -ε) (b := ε)
    (by linarith) (show ContinuousOn F (Icc (-ε) ε) from (by fun_prop : Continuous F).continuousOn)
    (show g b ∈ Icc (F (-ε)) (F ε) from
      ⟨le_of_lt (sub_neg.mp (by simpa [F] using (div_lt_iff₀ ht').mp hl)),
        le_of_lt (sub_pos.mp (by simpa [F] using (lt_div_iff₀ ht').mp hu))⟩)
  apply (div_le_iff₀ ht').mpr
  refine (infDist_le_dist_of_mem (y := b + t • (v + s • w)) hFs).trans ?_
  rw [dist_eq_norm, show b + t • u - (b + t • (v + s • w)) = t • ((c - s) • w) by
    rw [sub_smul, smul_sub]
    dsimp [v]
    simp only [smul_add, smul_sub]
    abel]
  rw [norm_smul, norm_smul, hwn, mul_one, Real.norm_of_nonneg ht'.le, mul_comm t]
  apply mul_le_mul_of_nonneg_right _ ht'.le
  rw [Real.norm_eq_abs]
  calc
    |c - s| ≤ |c| + |s| := abs_sub _ _
    _ ≤ |L u| / ‖L‖ + ε := by
      rw [abs_div, abs_of_nonneg hLn.le]
      exact add_le_add_left (abs_le.mpr hs) _

/-- The first-order distance to a regular level set is the absolute directional
derivative divided by the norm of the differential.

**Proof sketch.** Combine the nearest-point lower estimate with the intermediate-value
upper estimate, sending their errors to zero. -/
private lemma tendsto_level_infDist_div (hg : Continuous g) (hd : HasFDerivAt g L b)
    (hL : L ≠ 0) :
    Tendsto (fun t : ℝ => infDist (b + t • u) {z | g z = g b} / t) (𝓝[>] 0)
      (𝓝 (|L u| / ‖L‖)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_le_level_infDist (u := u) hg hd hL (half_pos hε),
    eventually_le_level_infDist_upper (u := u) hg hd hL (half_pos hε)] with t hl hu
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The first-order distance limit holds from both sides of the radius.

**Proof sketch.** Approach the central point along the two opposite ray
directions. The directional derivatives have the same absolute value,
so the one-sided distance limits agree. -/
private lemma tendsto_radial_level_infDist_div (hg : Continuous g) {a : E} {R : ℝ}
    (hd : HasFDerivAt g L (a + R • u)) (hL : L ≠ 0) :
    Tendsto (fun r : ℝ => infDist (a + r • u) {z | g z = g (a + R • u)} / |r - R|)
      (𝓝[≠] R) (𝓝 (|L u| / ‖L‖)) := by
  rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
  constructor
  · have harg : Tendsto (fun r : ℝ => R - r) (𝓝[<] R) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have h : Tendsto (fun r : ℝ => R - r)
            (𝓝 R) (𝓝 (R - R)) := (continuous_const.sub continuous_id).continuousAt
        simpa using h.mono_left (show 𝓝[<] R ≤ 𝓝 R from nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact mem_Ioi.mpr (sub_pos.mpr (mem_Iio.mp hr))
    have h := (tendsto_level_infDist_div (u := -u) hg hd hL).comp harg
    simp only [map_neg, abs_neg] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    dsimp [Function.comp_def]
    rw [abs_of_neg (sub_neg.mpr (mem_Iio.mp hr)), neg_sub,
      show a + R • u + (R - r) • -u = a + r • u by rw [smul_neg, sub_smul]; abel]
  · have harg : Tendsto (fun r : ℝ => r - R) (𝓝[>] R) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have h : Tendsto (fun r : ℝ => r - R)
            (𝓝 R) (𝓝 (R - R)) := (continuous_id.sub continuous_const).continuousAt
        simpa using h.mono_left (show 𝓝[>] R ≤ 𝓝 R from nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hr))
    have h := (tendsto_level_infDist_div (u := u) hg hd hL).comp harg
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    dsimp [Function.comp_def]
    rw [abs_of_pos (sub_pos.mpr (mem_Ioi.mp hr)),
      show a + R • u + (r - R) • u = a + r • u by rw [sub_smul]; abel]

omit [InnerProductSpace ℝ E] in
/-- The distance to a nonempty level set controls the change in value of a Lipschitz
function. -/
lemma abs_sub_le_mul_infDist_level {K : ℝ≥0} (hg : LipschitzWith K g) {c : ℝ}
    (hc : {z | g z = c}.Nonempty) (x : E) :
    |g x - c| ≤ K * infDist x {z | g z = c} := by
  have hS : IsClosed {z | g z = c} := isClosed_eq hg.continuous continuous_const
  obtain ⟨q, hq, hdist⟩ := hS.exists_infDist_eq_dist hc x
  rw [hdist, ← Real.dist_eq, ← (show g q = c from hq)]
  exact hg.dist_le_mul x q

/-- The derivative of a homogeneous ray restriction is its value at the ray direction. -/
lemma fderiv_apply_ray_of_posHomogeneous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : V → ℝ} {L : V →L[ℝ] ℝ} {u : V} {R : ℝ} (hR : 0 < R)
    (hh : ∀ r : ℝ, 0 ≤ r → p (r • u) = r * p u)
    (hd : HasFDerivAt p L (R • u)) : L u = p u := by
  have hcurve : HasDerivAt (fun r : ℝ => r • u) u R := by
    simpa using (hasDerivAt_id R).smul_const u
  have hd₁ := hd.comp_hasDerivAt R hcurve
  have hd₂ : HasDerivAt (fun r : ℝ => r * p u) (p u) R := by
    simpa using (hasDerivAt_id R).mul_const (p u)
  refine (hd₁.congr_of_eventuallyEq ?_).unique hd₂
  filter_upwards [lt_mem_nhds hR] with r hr
  exact (hh r hr.le).symm

omit [ProperSpace E] in
/-- At any positive radius the gauge has radial derivative equal to its value on the
unit direction. -/
lemma gauge_fderiv_apply_ray {C : Set E} {R : ℝ} (hR : 0 < R)
    (hd : HasFDerivAt (gauge C) L (R • u)) :
    L u = gauge C u :=
  fderiv_apply_ray_of_posHomogeneous hR
    (fun r hr => by rw [gauge_smul_of_nonneg hr, smul_eq_mul]) hd

/-- A finite positive gauge radius has a local first-order distance slope given by the
gauge differential. This is a local estimate used in the tube limit in [OD14, §11.4]. -/
lemma tendsto_radial_frontier_infDist_div {C : Set E} (hCv : Convex ℝ C) (hC : C ∈ 𝓝 0)
    {R : ℝ} (hR : 0 < R) (hRu : R * gauge C u = 1)
    (hd : HasFDerivAt (gauge C) L (R • u)) :
    Tendsto (fun r : ℝ => infDist (r • u) (frontier C) / |r - R|)
      (𝓝[≠] R) (𝓝 ((gauge C u) / ‖L‖)) := by
  have hgu : 0 < gauge C u := pos_of_mul_pos_right (by rw [hRu]; exact one_pos) hR.le
  have hLu : L u = gauge C u := gauge_fderiv_apply_ray (C := C) hR hd
  have hL : L ≠ 0 := by
    intro h
    rw [h, ContinuousLinearMap.zero_apply] at hLu
    linarith
  have hb : gauge C (R • u) = 1 := by
    rw [gauge_smul_of_nonneg hR.le, smul_eq_mul, hRu]
  have hlevel : {z | gauge C z = 1} = frontier C :=
    Set.ext fun _ => gauge_eq_one_iff_mem_frontier hCv hC
  have hd₀ : HasFDerivAt (gauge C) L (0 + R • u) := by simpa only [zero_add] using hd
  have h := tendsto_radial_level_infDist_div (u := u) (R := R) (a := (0 : E))
    (continuous_gauge hCv hC) hd₀ hL
  simpa only [zero_add, hb, hlevel, hLu, abs_of_pos hgu] using h

/-- The radial points in a small frontier tube lie within a linear distance of a finite
gauge radius. -/
lemma radial_frontier_localization {C : Set E} {K : ℝ≥0}
    (hCv : Convex ℝ C) (hC : C ∈ 𝓝 0) (hK : LipschitzWith K (gauge C))
    {R : ℝ} (hR : 0 < R) (hRu : R * gauge C u = 1)
    {r t : ℝ} (hr : 0 < r) (hrt : infDist (r • u) (frontier C) ≤ t / 2) :
    |r - R| ≤ (R * K / 2) * t := by
  have hset : frontier C = {z | gauge C z = 1} :=
    Set.ext fun _ => (gauge_eq_one_iff_mem_frontier hCv hC).symm
  have hb : gauge C (R • u) = 1 := by
    rw [gauge_smul_of_nonneg hR.le, smul_eq_mul, hRu]
  have hbound := abs_sub_le_mul_infDist_level hK ⟨R • u, hb⟩ (r • u)
  rw [← hset, gauge_smul_of_nonneg hr.le, smul_eq_mul] at hbound
  have hmul := mul_le_mul_of_nonneg_left
    (hbound.trans (mul_le_mul_of_nonneg_left hrt K.coe_nonneg)) hR.le
  have heq : R * |r * gauge C u - 1| = |r - R| := by
    calc
      _ = |R * (r * gauge C u - 1)| := by rw [abs_mul, abs_of_nonneg hR.le]
      _ = _ := by congr 1; linear_combination r * hRu
  rw [heq] at hmul
  convert hmul using 1
  ring

/-- A shrinking interval with both endpoints approaching the same point
has asymptotic density equal to the continuous integrand at that point.

**Proof sketch.** The indefinite integral is strictly differentiable, so its
increment equals the interval length times the limiting integrand up to an
error that is little-o of that length. -/
lemma tendsto_intervalIntegral_div_of_endpoints {ι : Type*} {l : Filter ι}
    {w : ℝ → ℝ} (hw : Continuous w) {a b ε : ι → ℝ} {R D : ℝ}
    (ha : Tendsto a l (𝓝 R)) (hb : Tendsto b l (𝓝 R))
    (hΔ : Tendsto (fun i => (b i - a i) / ε i) l (𝓝 D)) :
    Tendsto (fun i => (∫ r in a i..b i, w r) / ε i) l (𝓝 (w R * D)) := by
  let F (x : ℝ) := ∫ r in (0 : ℝ)..x, w r
  let Δ (i : ι) := b i - a i
  let err (i : ι) := F (b i) - F (a i) - Δ i * w R
  have hsmall : err =o[l] Δ := by
    have h := (hw.integral_hasStrictDerivAt 0 R).isLittleO.comp_tendsto
      (hb.prodMk_nhds ha)
    simpa only [err, F, Δ, smul_eq_mul, Function.comp_apply] using h
  have herr : Tendsto (fun i => err i / ε i) l (𝓝 0) := by
    convert hsmall.tendsto_div_nhds_zero.mul hΔ using 1
    · funext i
      by_cases hz : Δ i = 0
      · have heq : b i = a i := sub_eq_zero.mp hz
        simp [err, hz, heq]
      · change err i / ε i = err i / Δ i * (Δ i / ε i)
        rw [div_mul_div_comm, mul_comm (Δ i) (ε i), mul_div_mul_right _ _ hz]
    · simp
  convert (hΔ.mul (tendsto_const_nhds (x := w R))).add herr using 1
  · funext i
    simp only [err, Δ]
    have hsum : F (a i) + (∫ r in a i..b i, w r) = F (b i) :=
      intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable _ _)
        (hw.intervalIntegrable _ _)
    rw [show (∫ r in a i..b i, w r) = F (b i) - F (a i) by linarith]
    simp only [div_eq_mul_inv]
    ring
  · simp [mul_comm]

/-- Integrating a continuous weight over a shrinking interval gives its central
value times the first-order width of the interval.

**Proof sketch.** The affine endpoints converge to the central radius and
their difference divided by the scale is constant. Apply the shrinking
interval integral formula and use the endpoint order. -/
private lemma tendsto_integral_Icc_affine_div {w : ℝ → ℝ} (hw : Continuous w)
    (R : ℝ) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun t : ℝ => (∫ r in Icc (R + a * t) (R + b * t), w r) / t)
      (𝓝[>] 0) (𝓝 ((b - a) * w R)) := by
  have hcont (c : ℝ) : Tendsto (fun t : ℝ => R + c * t) (𝓝[>] 0) (𝓝 R) := by
    have h : Continuous (fun t : ℝ => R + c * t) := by fun_prop
    simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hwidth : Tendsto (fun t : ℝ => (R + b * t - (R + a * t)) / t)
      (𝓝[>] 0) (𝓝 (b - a)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : 0 < t := ht
    rw [show R + b * t - (R + a * t) = (b - a) * t by ring,
      mul_div_cancel_right₀ _ ht₀.ne']
  have hlimit := tendsto_intervalIntegral_div_of_endpoints hw (hcont a) (hcont b) hwidth
  rw [mul_comm (w R)] at hlimit
  refine hlimit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hle : R + a * t ≤ R + b * t :=
    add_le_add_left (mul_le_mul_of_nonneg_right hab (mem_Ioi.mp ht).le) R
  rw [intervalIntegral.integral_of_le hle, integral_Icc_eq_integral_Ioc]

/-- A distance sublevel set localized along a ray is asymptotically an interval
whose half-width is the distance threshold divided by the distance slope.

**Proof sketch.** Bound the distance by two nearby multiples of the radial
displacement. Localization forces the small sublevel set into the region where
these bounds hold. Integrate over the resulting enclosing and enclosed intervals,
then bring their slopes to the limiting slope. -/
lemma tendsto_radial_sublevel_integral {w d : ℝ → ℝ} {R k C : ℝ}
    (hw : Continuous w) (hw₀ : ∀ r > 0, 0 ≤ w r) (hd : Measurable d)
    (hR : 0 < R) (hk : 0 < k) (hzero : d R = 0)
    (hslope : Tendsto (fun r => d r / |r - R|) (𝓝[≠] R) (𝓝 k))
    (hlocal : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ r > 0, d r ≤ t / 2 → |r - R| ≤ C * t) :
    Tendsto (fun t : ℝ => (∫ r in {r | 0 < r ∧ d r ≤ t / 2}, w r) / t)
      (𝓝[>] 0) (𝓝 (w R / k)) := (by
  let S (t : ℝ) := {r : ℝ | 0 < r ∧ d r ≤ t / 2}
  let I (c t : ℝ) := Icc (R + (-(2 * c)⁻¹) * t) (R + (2 * c)⁻¹ * t)
  have hI (c : ℝ) (hc : 0 < c) :
      Tendsto (fun t : ℝ => (∫ r in I c t, w r) / t) (𝓝[>] 0) (𝓝 (w R / c)) := by
    rw [show w R / c = ((2 * c)⁻¹ - (-(2 * c)⁻¹)) * w R by field_simp; ring]
    exact tendsto_integral_Icc_affine_div hw R (neg_le_self (by positivity))
  have hsqueeze {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁k : c₁ < k) (hkc₂ : k < c₂) :
      ∀ᶠ t : ℝ in 𝓝[>] 0,
        (∫ r in I c₂ t, w r) / t ≤ (∫ r in S t, w r) / t ∧
          (∫ r in S t, w r) / t ≤ (∫ r in I c₁ t, w r) / t := by
    have hc₂ : 0 < c₂ := hc₁.trans (hc₁k.trans hkc₂)
    obtain ⟨δ, hδ, hsδ⟩ := Metric.mem_nhdsWithin_iff.mp
      (hslope.eventually (Ioo_mem_nhds hc₁k hkc₂))
    have hmul {c : ℝ} (hc : 0 < c) {t : ℝ} (_ht : 0 < t) {r : ℝ} :
        r ∈ I c t ↔ |r - R| ≤ t / (2 * c) := by
      rw [abs_le]
      dsimp [I]
      rw [mem_Icc]
      constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;>
        linarith only [hl, hu, show (2 * c)⁻¹ * t = t / (2 * c) by rw [div_eq_inv_mul],
          show (-(2 * c)⁻¹) * t = -(t / (2 * c)) by rw [div_eq_inv_mul, neg_mul]]
    have hsmall (c : ℝ) (h : 0 < c) (q : ℝ) :
        ∀ᶠ t : ℝ in 𝓝[>] 0, q * t < c :=
      ((continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
        (show q * (0 : ℝ) < c by simpa using h)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hlocal, hsmall δ hδ C,
      hsmall δ hδ (2 * c₂)⁻¹, hsmall R hR (2 * c₂)⁻¹,
      hsmall R hR (2 * c₁)⁻¹] with t ht hloc htδ htδ₂ htR htR₁
    have ht₀ : 0 < t := ht
    have hsub₂ : I c₂ t ⊆ S t := by
      intro r hr
      have hr' := (hmul hc₂ ht₀).mp hr
      rw [div_eq_inv_mul] at hr'
      have hr₀ : 0 < r := by
        linarith [abs_le.mp hr', htR]
      refine ⟨hr₀, ?_⟩
      by_cases heq : r = R
      · rw [heq, hzero]; positivity
      have hnear : r ∈ ball R δ ∩ ({R}ᶜ) := by
        simpa [Metric.mem_ball, Real.dist_eq, heq] using hr'.trans_lt htδ₂
      have hsd := (hsδ hnear).2
      have hpos : 0 < |r - R| := abs_pos.mpr (sub_ne_zero.mpr heq)
      have hle : d r ≤ c₂ * |r - R| := le_of_lt ((div_lt_iff₀ hpos).mp hsd)
      calc
        d r ≤ c₂ * |r - R| := hle
        _ ≤ c₂ * ((2 * c₂)⁻¹ * t) := mul_le_mul_of_nonneg_left hr' hc₂.le
        _ = t / 2 := by field_simp
    have hsub₁ : S t ⊆ I c₁ t := by
      rintro r ⟨hr₀, hdt⟩
      apply (hmul hc₁ ht₀).mpr
      by_cases heq : r = R
      · subst r; simp only [sub_self, abs_zero]; positivity
      have hnear : r ∈ ball R δ ∩ ({R}ᶜ) := by
        simpa [Metric.mem_ball, Real.dist_eq, heq] using (hloc r hr₀ hdt).trans_lt htδ
      have hsd := (hsδ hnear).1
      have hpos : 0 < |r - R| := abs_pos.mpr (sub_ne_zero.mpr heq)
      apply (le_div_iff₀ (by positivity : 0 < 2 * c₁)).mpr
      linarith [(lt_div_iff₀ hpos).mp hsd]
    have hS : MeasurableSet (S t) := measurableSet_Ioi.inter
      (measurableSet_le hd measurable_const)
    have hint₁ : IntegrableOn w (I c₁ t) := hw.integrableOn_Icc
    have hintS := hint₁.mono_set hsub₁
    have hmono {D B : Set ℝ} (hBi : IntegrableOn w B) (hBm : MeasurableSet B)
        (hB₀ : B ⊆ Ioi 0) (hDB : D ⊆ B) :
        (∫ r in D, w r) / t ≤ (∫ r in B, w r) / t :=
      div_le_div_of_nonneg_right
        (setIntegral_mono_set hBi ((ae_restrict_mem hBm).mono fun r hr => hw₀ r (hB₀ hr))
          (Eventually.of_forall hDB)) ht₀.le
    refine ⟨hmono hintS hS (fun r hr => hr.1) hsub₂, ?_⟩
    refine hmono hint₁ measurableSet_Icc (fun r hr => ?_) hsub₁
    have hr' := (hmul hc₁ ht₀).mp hr
    rw [div_eq_inv_mul] at hr'
    change 0 < r
    linarith [abs_le.mp hr', htR₁]
  have hdiv : ContinuousAt (fun c : ℝ => w R / c) k :=
    continuousAt_const.div continuousAt_id hk.ne'
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hnear : ∀ᶠ c : ℝ in 𝓝[>] k, a < w R / c :=
      (hdiv.eventually (lt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds
    obtain ⟨c, hac, hck⟩ := (hnear.and self_mem_nhdsWithin).exists
    filter_upwards [(hI c (hk.trans hck)).eventually (lt_mem_nhds hac),
      hsqueeze (half_pos hk) (half_lt_self hk) hck] with t ht hs
    exact ht.trans_le hs.1
  · intro b hb
    have hnear : ∀ᶠ c : ℝ in 𝓝[<] k, w R / c < b :=
      (hdiv.eventually (gt_mem_nhds hb)).filter_mono nhdsWithin_le_nhds
    have hpos : ∀ᶠ c : ℝ in 𝓝[<] k, 0 < c :=
      (lt_mem_nhds hk).filter_mono nhdsWithin_le_nhds
    obtain ⟨c, hbc, hc, hck⟩ := (hnear.and (hpos.and self_mem_nhdsWithin)).exists
    filter_upwards [(hI c hc).eventually (gt_mem_nhds hbc),
      hsqueeze hc hck (lt_add_one k)] with t ht hs
    exact hs.2.trans_lt ht
)

end BooleanAnalysis.GaussianSpace.ConvexSurface
