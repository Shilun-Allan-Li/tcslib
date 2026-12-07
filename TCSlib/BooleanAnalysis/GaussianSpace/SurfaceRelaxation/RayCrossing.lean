/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceRelaxation.Distance

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Rotation crossings on a convex ray

## Main definitions

A convex gauge determines the finite endpoint of a ray when its directional gauge is
positive. Rotation perturbs the endpoint and hence the radial disagreement interval.

## Main results

* `tendsto_lintegral_gauge_rotation_crossing_div` computes the limiting normalized
  crossing mass for an individual ray and Gaussian direction.
* `tendsto_lintegral_radial_mass_congr` transfers the limit through an eventually
  equivalent radial mask.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.4, equation (11.14).
-/

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal Interval

namespace BooleanAnalysis.GaussianSpace.ConvexSurface

/-- If the second endpoint moves with a first-order velocity, the unsigned
radial mass between the old and new endpoints changes at the absolute
velocity times the radial density. -/
private lemma tendsto_radial_crossing_mass_div {w b : ℝ → ℝ} (hw : Continuous w)
    {R v : ℝ} (hb : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 R))
    (hv : Tendsto (fun ε => (b ε - R) / ε) (𝓝[>] (0 : ℝ)) (𝓝 v)) :
    Tendsto (fun ε : ℝ => |∫ r in R..b ε, w r| / ε) (𝓝[>] (0 : ℝ))
      (𝓝 (|w R| * |v|)) := by
  rw [← abs_mul]
  refine (tendsto_intervalIntegral_div_of_endpoints hw tendsto_const_nhds hb hv).abs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [abs_div, abs_of_pos hε]

/-- The velocity of a point on a moving ray under Gaussian rotation is
the sum of its radial velocity and the auxiliary Gaussian vector. -/
private lemma hasDerivAt_rotate_radial_ray {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c u y : V) (R t : ℝ) :
    HasDerivAt (fun θ : ℝ => (Real.cos θ) • (c + (R + θ * t) • u)
      + (Real.sin θ) • y - c) (t • u + y) 0 := by
  have hr : HasDerivAt (fun θ : ℝ => R + θ * t) t 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const t).const_add R
  simpa only [Real.cos_zero, Real.sin_zero, neg_zero, one_smul, zero_smul, zero_add, add_zero]
    using (((Real.hasDerivAt_cos 0).smul (hr.smul_const u |>.const_add c)).add
      ((Real.hasDerivAt_sin 0).smul_const y)).sub_const c

/-- The rotation changes the ray endpoint with velocity given by differentiating
its boundary gauge equation.

**Proof sketch.** Test the gauge at radii moving at the predicted velocity
plus and minus a positive error. The linearized gauge increases for the upper
test and decreases for the lower test. Ray membership places the true
endpoint between the test points. -/
private lemma tendsto_rotated_ray_endpoint_div {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : V → ℝ} {L : V →L[ℝ] ℝ} {c u y : V} {R : ℝ} {b : ℝ → ℝ}
    (hR : 0 < R) (hp : p (R • u) = 1) (hL : L u = R⁻¹)
    (hder : HasFDerivAt p L (R • u))
    (hcut : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ r ≥ 0,
      p ((Real.cos θ) • (c + r • u) + (Real.sin θ) • y - c) ≤ 1 ↔ r ≤ b θ) :
    Tendsto (fun θ => (b θ - R) / θ) (𝓝[>] (0 : ℝ)) (𝓝 (-R * L y)) := by
  let q (t θ : ℝ) := (Real.cos θ) • (c + (R + θ * t) • u) + (Real.sin θ) • y - c
  let v := -R * L y
  have hq (t : ℝ) :
      Tendsto (fun θ => (p (q t θ) - 1) / θ) (𝓝[>] (0 : ℝ)) (𝓝 (t / R + L y)) := by
    have hq₀ : q t 0 = R • u := by simp [q, add_comm c]
    have h := HasFDerivAt.comp_hasDerivAt 0 (hq₀ ▸ hder)
      (hasDerivAt_rotate_radial_ray c u y R t)
    change HasDerivAt (fun θ => p (q t θ)) (L (t • u + y)) 0 at h
    have hcoef : L (t • u + y) = t / R + L y := by
      simp only [map_add, map_smul, smul_eq_mul, hL, div_eq_mul_inv]
    rw [← hcoef]
    convert h.tendsto_slope_zero_right using 1
    funext θ
    simp only [zero_add, smul_eq_mul]
    change (p (q t θ) - 1) / θ = θ⁻¹ * (p (q t θ) - p (q t 0))
    rw [hq₀, hp, div_eq_mul_inv, mul_comm]
  have hrad (t : ℝ) : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 ≤ R + θ * t := by
    have hc : Continuous (fun θ : ℝ => R + θ * t) := by fun_prop
    have ht : Tendsto (fun θ : ℝ => R + θ * t) (𝓝[>] (0 : ℝ)) (𝓝 R) := by
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (ht.eventually_const_lt hR).mono fun _ h => h.le
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hθ : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ := self_mem_nhdsWithin
  -- Use half the requested error so that a boundary point in the lower test
  -- still implies the strict neighborhood inequality.
  have hlo : (v - ε / 2) / R + L y < 0 := by
    dsimp [v]
    rw [sub_div, neg_mul, neg_div, mul_div_cancel_left₀ _ hR.ne']
    exact by linarith [div_pos (half_pos hε) hR]
  have hhi : 0 < (v + ε / 2) / R + L y := by
    dsimp [v]
    rw [add_div, neg_mul, neg_div, mul_div_cancel_left₀ _ hR.ne']
    exact by linarith [div_pos (half_pos hε) hR]
  filter_upwards [hcut, hθ, hrad (v - ε / 2), hrad (v + ε / 2),
    (hq (v - ε / 2)).eventually_lt_const hlo, (hq (v + ε / 2)).eventually_const_lt hhi]
    with θ hc hθ hrl hrh hl hu
  have hl' : R + θ * (v - ε / 2) ≤ b θ :=
    (hc _ hrl).mp (by
      have hh := (div_lt_iff₀ hθ).mp hl
      change p (q (v - ε / 2) θ) ≤ 1
      linarith)
  have hu' : b θ < R + θ * (v + ε / 2) :=
    lt_of_not_ge fun h => by
      have hh := (hc _ hrh).mpr h
      have hh' := (lt_div_iff₀ hθ).mp hu
      change p (q (v + ε / 2) θ) ≤ 1 at hh
      linarith
  have hlow : v - ε / 2 ≤ (b θ - R) / θ := (le_div_iff₀ hθ).mpr (by linarith)
  have hhigh : (b θ - R) / θ < v + ε / 2 := (div_lt_iff₀ hθ).mpr (by linarith)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A closed, order-convex set of nonnegative radii containing zero and
excluding a positive radius is the interval up to its largest radius. -/
private lemma eq_Icc_zero_csSup_of_closed_ordConnected {s : Set ℝ} (hs : IsClosed s)
    (hord : s.OrdConnected) (h₀ : 0 ∈ s) (hpos : s ⊆ Ici 0)
    {a : ℝ} (ha : 0 < a) (hnot : a ∉ s) :
    s = Icc 0 (sSup s) := by
  have hb : BddAbove s := ⟨a, fun r hr => le_of_not_ge fun h =>
    hnot (hord.out h₀ hr ⟨ha.le, h⟩)⟩
  have hlast := hs.csSup_mem ⟨0, h₀⟩ hb
  ext r
  exact ⟨fun hr => ⟨hpos hr, le_csSup hb hr⟩,
    fun hr => hord.out h₀ hlast hr⟩

/-- For a ray ending at a positive finite gauge boundary, small rotations
keep the section a closed initial interval of radii.

**Proof sketch.** A point at radius zero stays strictly inside while the
point at twice the original radius stays strictly outside. Closedness and
convexity on the ray give the asserted initial interval. -/
private lemma eventually_rotated_ray_endpoint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : V → ℝ} {c u y : V} {R : ℝ}
    (hc : Continuous p) (hconv : Convex ℝ {x | p x ≤ 1})
    (h₀ : p 0 = 0) (hR : 0 < R) (hp : p ((2 * R) • u) = 2) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (r : ℝ) (_ : 0 ≤ r),
      p ((Real.cos θ) • (c + r • u) + (Real.sin θ) • y - c) ≤ 1 ↔
        r ≤ sSup {r : ℝ | 0 ≤ r ∧
          p ((Real.cos θ) • (c + r • u) + (Real.sin θ) • y - c) ≤ 1} := by
  let Q (θ r : ℝ) := (Real.cos θ) • (c + r • u) + (Real.sin θ) • y - c
  have hq θ : Continuous (Q θ) := by dsimp [Q]; fun_prop
  have ht r : Tendsto (fun θ => p (Q θ r)) (𝓝[>] (0 : ℝ)) (𝓝 (p (r • u))) := by
    have hcon : Continuous (fun θ => p (Q θ r)) := by dsimp [Q]; fun_prop
    simpa [Q, add_comm c] using (hcon.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsmall₀ : ∀ᶠ θ in 𝓝[>] (0 : ℝ), p (Q θ 0) < 1 := by
    apply (ht 0).eventually_lt_const
    simp [h₀]
  have hsmall₂ : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 1 < p (Q θ (2 * R)) :=
    (ht (2 * R)).eventually_const_lt (by rw [hp]; norm_num)
  filter_upwards [hsmall₀, hsmall₂] with θ hθ₀ hθ₂
  let s : Set ℝ := Ici 0 ∩ (Q θ) ⁻¹' {x | p x ≤ 1}
  have hs : IsClosed s := isClosed_Ici.inter ((isClosed_le hc continuous_const).preimage (hq θ))
  have hQ : Q θ = AffineMap.lineMap (Q θ 0) (Q θ 0 + (Real.cos θ) • u) := by
    funext r
    dsimp only [Q]
    simp only [AffineMap.lineMap_apply_module', zero_smul, add_zero, add_sub_cancel_left,
      smul_add, smul_comm (Real.cos θ) r]
    abel
  have hcv : Convex ℝ s := (convex_Ici 0).inter
    (show Convex ℝ ((Q θ) ⁻¹' _) by rw [hQ]; exact hconv.affine_preimage _)
  have heq := eq_Icc_zero_csSup_of_closed_ordConnected hs hcv.ordConnected
    (show 0 ∈ s from ⟨(le_rfl : (0 : ℝ) ≤ 0), hθ₀.le⟩) inter_subset_left
    (show 0 < 2 * R by positivity) (show 2 * R ∉ s from fun h => hθ₂.not_ge h.2)
  intro r hr
  have hmem : r ∈ s ↔ r ∈ Icc 0 (sSup s) := Set.ext_iff.mp heq r
  change (0 ≤ r ∧ p (Q θ r) ≤ 1) ↔ 0 ≤ r ∧ r ≤ sSup s at hmem
  change p (Q θ r) ≤ 1 ↔ r ≤ sSup s
  simpa only [hr, true_and] using hmem

/-- A radial disagreement set between two positive thresholds has mass
equal to the absolute value of the real interval integral.

**Proof sketch.** The disagreement set is the half-open interval between the
thresholds. Its nonnegative mass agrees with the real integral over the
interval, whose orientation is accounted for by the absolute value. -/
private lemma lintegral_radial_crossing_eq_abs_intervalIntegral {w : ℝ → ℝ} {S : Set ℝ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : Continuous w)
    (hnonneg : ∀ r > 0, 0 ≤ w r)
    (hS : ∀ r > 0, r ∈ S ↔ ¬ (r ≤ a ↔ r ≤ b)) :
    (∫⁻ r in Ioi (0 : ℝ), S.indicator (fun s => ENNReal.ofReal (w s)) r) =
    ENNReal.ofReal |∫ r in a..b, w r| := by
  have hsub : Set.uIoc a b ⊆ Ioi (0 : ℝ) := by
    intro r hr
    rcases mem_uIoc.mp hr with h | h
    · exact ha.trans h.1
    · exact hb.trans h.1
  calc
    _ = ∫⁻ r in Ioi (0 : ℝ), (Set.uIoc a b).indicator (fun s => ENNReal.ofReal (w s)) r := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hm : r ∈ S ↔ r ∈ Set.uIoc a b := by
        rw [hS r hr, mem_uIoc]
        by_cases h₁ : r ≤ a <;> by_cases h₂ : r ≤ b <;>
          simp [h₁, h₂, ← not_le]
      by_cases h : r ∈ S
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hm.mp h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hm.mpr h'))]
    _ = _ := by
      rw [setLIntegral_indicator measurableSet_uIoc, inter_eq_left.mpr hsub,
        intervalIntegral.abs_integral_eq_abs_integral_uIoc]
      have hn : ∀ᵐ r ∂(volume.restrict (Set.uIoc a b)), 0 ≤ w r :=
        (ae_restrict_mem measurableSet_uIoc).mono fun r hr => hnonneg r (hsub hr)
      rw [abs_of_nonneg (integral_nonneg_of_ae hn)]
      exact (ofReal_integral_eq_lintegral_ofReal (hw.intervalIntegrable a b).def' hn).symm

/-- If two positive radial cutoffs agree in the limit, the normalized mass of
their disagreement tends to the density times their relative speed.

**Proof sketch.** For small angles the disagreement is the interval between
the old and new cutoffs. Use the strict derivative of the primitive of the
density to evaluate its normalized mass. -/
private lemma tendsto_lintegral_radial_crossing_div {w b : ℝ → ℝ} {S : ℝ → Set ℝ}
    (hw : Continuous w) (hnonneg : ∀ r > 0, 0 ≤ w r) {R v : ℝ} (hR : 0 < R)
    (hv : Tendsto (fun θ => (b θ - R) / θ) (𝓝[>] (0 : ℝ)) (𝓝 v))
    (hS : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ r > 0, r ∈ S θ ↔ ¬ (r ≤ R ↔ r ≤ b θ)) :
    Tendsto (fun θ =>
      (∫⁻ r in Ioi (0 : ℝ), (S θ).indicator (fun s => ENNReal.ofReal (w s)) r) /
        ENNReal.ofReal θ) (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (w R * |v|))) := by
  have hθ : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ := self_mem_nhdsWithin
  have h0 : Tendsto (fun θ : ℝ => θ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hb : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 R) := by
    have ht := (hv.mul h0).add (tendsto_const_nhds (x := R))
    rw [mul_zero, zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [hθ] with θ hθ
    rw [div_mul_cancel₀ _ hθ.ne', sub_add_cancel]
  have hlim := ENNReal.tendsto_ofReal (tendsto_radial_crossing_mass_div hw hb hv)
  rw [abs_of_nonneg (hnonneg R hR)] at hlim
  refine hlim.congr' ?_
  filter_upwards [hθ, hb.eventually_const_lt hR, hS] with θ hθ hbpos hcut
  rw [ENNReal.ofReal_div_of_pos hθ,
    lintegral_radial_crossing_eq_abs_intervalIntegral hR hbpos hw hnonneg hcut]

/-- The pointwise radial rotation crossing coefficient for a convex gauge is
the radial weight times the absolute first-order endpoint velocity.
[OD14, §11.4, equation (11.14)]

**Proof sketch.** If the gauge is positive on the unit direction, the
intersection with the ray has finite endpoint and the differentiated boundary
equation controls its motion. If the gauge vanishes on the direction,
subadditivity keeps the entire ray inside for small angles. -/
lemma tendsto_lintegral_gauge_rotation_crossing_div {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {p : V → ℝ} (hc : Continuous p)
    (hn : ∀ x, 0 ≤ p x) (hzero : p 0 = 0)
    (hcv : Convex ℝ {x | p x ≤ 1}) (hadd : ∀ x y, p (x + y) ≤ p x + p y)
    (hh : ∀ (r : ℝ), 0 ≤ r → ∀ x, p (r • x) = r * p x)
    (c u y : V) {w : ℝ → ℝ} (hw : Continuous w) (hwn : ∀ r > 0, 0 ≤ w r)
    (hder : 0 < p u → DifferentiableAt ℝ p ((p u)⁻¹ • u)) :
    Tendsto (fun θ =>
      (∫⁻ r in Ioi (0 : ℝ), {s : ℝ |
        ¬ (p (s • u) ≤ 1 ↔
         p ((Real.cos θ) • (c + s • u) + (Real.sin θ) • y - c) ≤ 1)}.indicator
          (fun s => ENNReal.ofReal (w s)) r) / ENNReal.ofReal θ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (if 0 < p u then ENNReal.ofReal
        (w (p u)⁻¹ * |(p u)⁻¹ * fderiv ℝ p ((p u)⁻¹ • u) y|) else 0)) := (by
  let Q (θ r : ℝ) := (Real.cos θ) • (c + r • u) + (Real.sin θ) • y - c
  let S (θ : ℝ) := {s : ℝ | ¬ (p (s • u) ≤ 1 ↔ p (Q θ s) ≤ 1)}
  by_cases hpu : 0 < p u
  · rw [if_pos hpu]
    let R : ℝ := (p u)⁻¹
    have hR : 0 < R := inv_pos.mpr hpu
    have hp : p (R • u) = 1 := by
      rw [hh R hR.le, show R = (p u)⁻¹ from rfl, inv_mul_cancel₀ hpu.ne']
    have hp2 : p ((2 * R) • u) = 2 := by
      rw [hh _ (by positivity), mul_assoc, ← hh R hR.le, hp, mul_one]
    have hcut := eventually_rotated_ray_endpoint (c := c) (y := y) hc hcv hzero hR hp2
    have hdf := (hder hpu).hasFDerivAt
    have hL : fderiv ℝ p (R • u) u = R⁻¹ := by
      simpa only [R, inv_inv] using
        fderiv_apply_ray_of_posHomogeneous hR (fun r hr => hh r hr u) hdf
    have hvel := tendsto_rotated_ray_endpoint_div hR hp hL hdf hcut
    have hS : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ r > 0, r ∈ S θ ↔
        ¬ (r ≤ R ↔ r ≤ sSup {s : ℝ | 0 ≤ s ∧ p (Q θ s) ≤ 1}) := by
      filter_upwards [hcut] with θ hθ
      intro r hr
      change ¬ (p (r • u) ≤ 1 ↔ p (Q θ r) ≤ 1) ↔ _
      rw [hθ r hr.le, hh r hr.le, ← le_div_iff₀ hpu, one_div]
    simpa only [neg_mul, abs_neg] using
      tendsto_lintegral_radial_crossing_div hw hwn hR hvel hS
  · rw [if_neg hpu]
    have hpu₀ : p u = 0 := le_antisymm (le_of_not_gt hpu) (hn u)
    have hcos : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < Real.cos θ :=
      ((Real.continuous_cos.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).eventually_const_lt
        (by rw [Real.cos_zero]; norm_num)
    have hQ₀ : ∀ᶠ θ in 𝓝[>] (0 : ℝ), p (Q θ 0) < 1 := by
      have hc' : Continuous (fun θ => p (Q θ 0)) := by dsimp [Q]; fun_prop
      apply ((hc'.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const
      simp [Q, hzero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hcos, hQ₀] with θ hθ h₀
    change 0 = (∫⁻ r in Ioi (0 : ℝ), (S θ).indicator
      (fun s => ENNReal.ofReal (w s)) r) / ENNReal.ofReal θ
    have hz : (∫⁻ r in Ioi (0 : ℝ), (S θ).indicator
        (fun s => ENNReal.ofReal (w s)) r) = 0 := by
      rw [← lintegral_zero (μ := volume.restrict (Ioi (0 : ℝ)))]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hsum : Q θ r = Q θ 0 + ((Real.cos θ) * r) • u := by
        simp only [Q, zero_smul, add_zero, smul_add, mul_smul, smul_zero]
        abel
      have hnew : p (Q θ r) ≤ 1 := by
        rw [hsum]
        refine (hadd _ _).trans ?_
        rw [hh _ (mul_nonneg hθ.le hr.le), hpu₀, mul_zero, add_zero]
        exact h₀.le
      have hold : p (r • u) ≤ 1 := by rw [hh _ hr.le, hpu₀, mul_zero]; norm_num
      exact Set.indicator_of_notMem (show r ∉ S θ from fun h => h (iff_of_true hold hnew)) _
    rw [hz, ENNReal.zero_div]
)

/-- The normalized radial mass is unaffected by an eventual change of the
crossing set away from the open positive ray. -/
lemma tendsto_lintegral_radial_mass_congr {s t : ℝ → Set ℝ}
    {w : ℝ → ℝ≥0∞} {a : ℝ≥0∞}
    (hst : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ r > 0, r ∈ s θ ↔ r ∈ t θ)
    (ht : Tendsto (fun θ => (∫⁻ r in Ioi (0 : ℝ), (t θ).indicator w r) /
      ENNReal.ofReal θ) (𝓝[>] (0 : ℝ)) (𝓝 a)) :
    Tendsto (fun θ => (∫⁻ r in Ioi (0 : ℝ), (s θ).indicator w r) /
      ENNReal.ofReal θ) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  refine ht.congr' ?_
  filter_upwards [hst] with θ hθ
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  by_cases hm : r ∈ s θ
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem ((hθ r hr).mp hm)]
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun h => hm ((hθ r hr).mpr h))]


end BooleanAnalysis.GaussianSpace.ConvexSurface
