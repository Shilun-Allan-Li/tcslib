/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceArea
import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceApproximation
import TCSlib.BooleanAnalysis.GaussianSpace.Noise
import TCSlib.BooleanAnalysis.GaussianSpace.OrnsteinUhlenbeck.Localization
import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceRelaxation.FiniteUnion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Thickening

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Surface area as relaxed Gaussian variation

## Main definitions

* `gaussianGradientLength`: Euclidean length of the coordinate derivatives.
* `IsSurfaceApproximatingSequence`: the smooth finite-energy L¹ approximations
  in the source's definition of perimeter.
* `relaxedGaussianSurfaceArea`: their infimum of lower limiting gradient integrals.
* `gaussianMinkowskiContent`: symmetric Euclidean frontier-tube content.

## Main results

Equality with the existing rotation perimeter, attainment by its existing
averaged indicators, regular-boundary comparison, and finite-energy Gaussian
Bobkov.

## Contents

* `SurfaceRelaxation.Distance` proves first-order distance and radial tube limits.
* `SurfaceRelaxation.Polar` supplies the shifted Gaussian polar formulas.
* `SurfaceRelaxation.RayCrossing` computes the moving radial crossing limit.
* `SurfaceRelaxation.MaskedTube` and `SurfaceRelaxation.MaskedCrossing` integrate locally complete masks.
* `SurfaceRelaxation.FiniteUnion` assembles the convex-union comparison.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.4, equations (11.13)–(11.15), Definition 11.48.
-/

open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal Topology

namespace BooleanAnalysis.GaussianSpace

open ThresholdFunctions

/-- The Euclidean gradient length of a real function on the existing vector
carrier, explicitly summing coordinate derivatives rather than using its sup norm.
[OD14, Def. 11.48] Smoothness is imposed by the uses of this totalized expression. -/
noncomputable def gaussianGradientLength {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ((fderiv ℝ f x) (Pi.single i 1)) ^ 2)

/-- Smooth unit-interval functions approximate a set in Gaussian L¹, with every
first partial derivative in Gaussian L². [OD14, Def. 11.48] -/
def IsSurfaceApproximatingSequence {n : ℕ} (A : Set (Fin n → ℝ))
    (f : ℕ → (Fin n → ℝ) → ℝ) : Prop :=
  (∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (f m) ∧
    (∀ x, f m x ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ i : Fin n, MemLp (fun x => (fderiv ℝ (f m) x) (Pi.single i 1))
      2 (Measure.pi fun _ : Fin n => standardGaussianMeasure)) ∧
  Tendsto (fun m => ∫ x, |f m x - A.indicator (fun _ => (1 : ℝ)) x|
    ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure)) atTop (𝓝 0)

/-- The relaxed Gaussian perimeter is the infimum over admissible smooth
approximations of the lower limiting expected gradient length.
[OD14, Def. 11.48] Empty admissible classes have value infinity. -/
noncomputable def relaxedGaussianSurfaceArea {n : ℕ} (A : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  ⨅ f : ℕ → (Fin n → ℝ) → ℝ, ⨅ (_h : IsSurfaceApproximatingSequence A f),
    liminf (fun m => ∫⁻ x, ENNReal.ofReal (gaussianGradientLength (f m) x)
      ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure)) atTop

/-- The symmetric Gaussian Minkowski content uses an ε/2 Euclidean neighborhood
of the topological frontier, divided by ε. [OD14, equation (11.13)]
The extended distance gives an empty tube for an empty frontier, including the
empty and full sets. Euclidean transport avoids the vector carrier's sup metric. -/
noncomputable def gaussianMinkowskiContent {n : ℕ} (A : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  liminf (fun ε : ℝ =>
    (Measure.pi fun _ : Fin n => standardGaussianMeasure)
      {x | EMetric.infEdist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))
        ((WithLp.toLp 2) '' frontier A) ≤ ENNReal.ofReal (ε / 2)} /
      ENNReal.ofReal ε) (𝓝[>] (0 : ℝ))

open private lintegral_rotation_diff_le from TCSlib.BooleanAnalysis.GaussianSpace.SurfaceApproximation

local notation "γ" => Measure.pi (fun _ : Fin _ => standardGaussianMeasure)
local notation "ρ" => ContinuousLinearMap.rotation
private local instance : IsProbabilityMeasure standardGaussianMeasure :=
  standardGaussianMeasure_eq ▸ inferInstance

/-- The absolute change of an indicator along a rotation integrates to the
probability that the endpoints disagree. -/
private lemma rotationSensitivity_ofReal_eq_lintegral {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : MeasurableSet A) (t : ℝ) :
    ENNReal.ofReal (rotationSensitivity A t) =
      ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ),
        ENNReal.ofReal |A.indicator (fun _ => (1 : ℝ)) (ρ t z).1 -
          A.indicator (fun _ => (1 : ℝ)) z.1| ∂((γ).prod γ) := by
  let D := {z : (Fin n → ℝ) × (Fin n → ℝ) | ¬ (z.1 ∈ A ↔ (ρ t z).1 ∈ A)}
  have hD : MeasurableSet D := measurableSet_indicatorDisagreement hA measurable_fst
    (measurable_fst.comp (measurePreserving_gaussianRotation t).measurable)
  rw [rotationSensitivity_eq, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change ((γ).prod γ) D = _
  rw [← lintegral_indicator_one hD]
  refine lintegral_congr fun z => ?_
  by_cases hx : z.1 ∈ A <;> by_cases hy : (ρ t z).1 ∈ A <;> simp [D, hx, hy]

/-- At a fixed positive angle, the normalized rotation sensitivity is bounded
by the lower limit of the gradient integrals of an admissible sequence.

**Proof sketch.** Insert the approximating function at both rotation
endpoints. The two endpoint errors have the same Gaussian L¹ integral.
Bound the remaining rotation difference by integrating its directional
derivative along the arc, then take the lower limit. -/
private lemma rotation_quotient_le_liminf_gradient {n : ℕ} {A : Set (Fin n → ℝ)}
    {f : ℕ → (Fin n → ℝ) → ℝ} (hA : MeasurableSet A)
    (hf : IsSurfaceApproximatingSequence A f) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (Real.sqrt (Real.pi / 2) * rotationSensitivity A t / t) ≤
      liminf (fun k => ∫⁻ x, ENNReal.ofReal (gaussianGradientLength (f k) x) ∂γ) atTop := by
  let e (k : ℕ) := ENNReal.ofReal (∫ x, |f k x - A.indicator (fun _ => (1 : ℝ)) x| ∂γ)
  let g (k : ℕ) := ∫⁻ x, ENNReal.ofReal (gaussianGradientLength (f k) x) ∂γ
  let c := ENNReal.ofReal t * ENNReal.ofReal (2 * standardGaussianPDF 0)
  have hind : Measurable (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ))) :=
    measurable_const.indicator hA
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hf.2
  have hmoment : ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
      ENNReal.ofReal (2 * standardGaussianPDF 0) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), gaussian_surface_normalization,
      ENNReal.ofReal_one]
  have hbound (k : ℕ) : ENNReal.ofReal (rotationSensitivity A t) ≤ c * g k + (e k + e k) := by
    let I := A.indicator (fun _ : Fin n → ℝ => (1 : ℝ))
    let E := fun x => ENNReal.ofReal |f k x - I x|
    let R : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ := fun z => (ρ t z).1
    let V : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ :=
      fun z => ENNReal.ofReal |f k (R z) - f k z.1|
    have hs := (hf.1 k).1
    have hR : MeasurePreserving R ((γ).prod γ) γ :=
      measurePreserving_fst.comp (measurePreserving_gaussianRotation t)
    have hE : Measurable E := ((hs.continuous.measurable.sub hind).abs).ennreal_ofReal
    have hV : Measurable V :=
      (((hs.continuous.measurable.comp hR.measurable).sub
        (hs.continuous.measurable.comp measurable_fst)).abs).ennreal_ofReal
    have heq : (∫⁻ x, E x ∂γ) = e k := by
      apply (ofReal_integral_eq_lintegral_ofReal _ (Eventually.of_forall fun _ => abs_nonneg _)).symm
      apply Integrable.abs
      exact ((memLp_of_bounded (Eventually.of_forall (hf.1 k).2.1)
        hs.continuous.aestronglyMeasurable 1).integrable le_rfl).sub
          ((integrable_const (1 : ℝ)).indicator hA)
    have htriangle (z : (Fin n → ℝ) × (Fin n → ℝ)) :
        ENNReal.ofReal |I (R z) - I z.1| ≤ V z + (E (R z) + E z.1) := by
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
        ← ENNReal.ofReal_add (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      have h₁ := abs_sub_le (I (R z)) (f k (R z)) (I z.1)
      have h₂ := abs_sub_le (f k (R z)) (f k z.1) (I z.1)
      rw [abs_sub_comm (I (R z)) (f k (R z))] at h₁
      change _ ≤ |f k (R z) - f k z.1| + (|f k (R z) - I (R z)| + |f k z.1 - I z.1|)
      linarith only [h₁, h₂]
    rw [rotationSensitivity_ofReal_eq_lintegral hA]
    refine (lintegral_mono htriangle).trans ?_
    rw [lintegral_add_left hV, lintegral_add_left
        (show Measurable (fun z => E (R z)) from hE.comp hR.measurable),
      ← lintegral_map hE hR.measurable, hR.map_eq,
      ← lintegral_map hE measurable_fst,
      (measurePreserving_fst (μ := γ) (ν := γ)).map_eq, heq]
    apply add_le_add_right
    have hv := lintegral_rotation_diff_le
      (fun x => (hs.differentiable (by simp) x).hasFDerivAt)
      (hs.continuous_fderiv (by simp)) ht.le
    rw [lintegral_gaussianLinearMap_family _ (hs.continuous_fderiv (by simp))] at hv
    simpa only [V, R, c, g, gaussianGradientLength, mul_comm, mul_assoc, mul_left_comm] using hv
  have hlim : ENNReal.ofReal (rotationSensitivity A t) ≤ c * liminf g atTop := by
    have hzero : Tendsto (fun k => e k + e k) atTop (𝓝 0) := by simpa using he.add he
    have hh := le_liminf_of_le (f := atTop) (by isBoundedDefault) (Eventually.of_forall hbound)
    change _ ≤ liminf ((fun k => c * g k) + (fun k => e k + e k)) atTop at hh
    rw [ENNReal.liminf_add_of_right_tendsto_zero hzero] at hh
    refine hh.trans ?_
    simpa only [Pi.mul_apply, limsup_const] using
      (ENNReal.liminf_mul_le (u := fun _ : ℕ => c) (v := g) (f := atTop)
        (Or.inl (by
          rw [limsup_const]
          exact mul_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr ht))
            (ne_of_gt (ENNReal.ofReal_pos.mpr (by have := standardGaussianPDF_pos 0; positivity)))))
        (Or.inl (by
          rw [limsup_const]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)))
  rw [ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr ht)) ENNReal.ofReal_ne_top).mpr
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt (Real.pi / 2)) * (c * liminf g atTop) :=
      mul_le_mul_left' hlim _
    _ = _ := by
      dsimp [c]
      calc
        _ = (ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
              ENNReal.ofReal (2 * standardGaussianPDF 0)) *
            (liminf g atTop * ENNReal.ofReal t) := by ac_rfl
        _ = _ := by rw [hmoment, one_mul]

/-- Rotation area is a lower bound for the limiting cost of every admissible
smooth approximation. -/
private lemma surfaceArea_le_liminf_gradient {n : ℕ} {A : Set (Fin n → ℝ)}
    {f : ℕ → (Fin n → ℝ) → ℝ} (hA : MeasurableSet A)
    (hf : IsSurfaceApproximatingSequence A f) :
    gaussianSurfaceArea A ≤
      liminf (fun k => ∫⁻ x, ENNReal.ofReal (gaussianGradientLength (f k) x) ∂γ) atTop := by
  apply le_of_tendsto (surfaceArea_rotation_limit hA)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact rotation_quotient_le_liminf_gradient hA hf ht

/-- Positive interior-angle averages are smooth and have bounded partial
derivatives, hence square-integrable partials under Gaussian measure.

**Proof sketch.** Identify the average with smooth Gaussian noise at the
cosine correlation. The derivative operator is uniformly bounded, so each
coordinate derivative is bounded and belongs to Gaussian L². -/
private lemma averagedIndicator_finite_energy {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : MeasurableSet A) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (averagedGaussianIndicator A t) ∧
      ∀ i : Fin n, MemLp
        (fun x => fderiv ℝ (averagedGaussianIndicator A t) x (Pi.single i 1)) 2 γ := by
  have htπ : t < Real.pi := by linarith [ht.2, Real.pi_pos]
  have hsin := (Real.sin_pos_of_pos_of_lt_pi ht.1 htπ).ne'
  have hcos : Real.cos t ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have hp := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      linarith
    · simpa using Real.strictAntiOn_cos
        (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
        ⟨ht.1.le, htπ.le⟩ ht.1
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) (averagedGaussianIndicator A t) := by
    rw [← gaussianNoise_indicator_eq_averaged t ⟨ht.1.le, htπ.le⟩]
    exact gaussianNoise_smooth hcos ((integrable_const (1 : ℝ)).indicator hA)
  refine ⟨hs, fun i => ?_⟩
  let B := (n : ℝ) * (1 + 1 / (Real.sin t ^ 2))
  refine MemLp.of_bound
    (((hs.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable)
    (B * ‖(Pi.single i 1 : Fin n → ℝ)‖) (Eventually.of_forall fun x => ?_)
  exact ((fderiv ℝ (averagedGaussianIndicator A t) x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_averagedGaussianIndicator_le hA t hsin x) (norm_nonneg _))

/-- Gaussian smoothing provides an admissible sequence whose energy is bounded
termwise by rotation area. -/
private lemma averagedIndicator_approximation {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : MeasurableSet A) (θ : ℕ → ℝ)
    (hθ : ∀ k, θ k ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (htend : Tendsto θ atTop (𝓝 0)) :
    IsSurfaceApproximatingSequence A (fun k => averagedGaussianIndicator A (θ k)) ∧
      ∀ k, (∫⁻ x, ENNReal.ofReal
        (gaussianGradientLength (averagedGaussianIndicator A (θ k)) x) ∂γ) ≤ gaussianSurfaceArea A := by
  have hs (k : ℕ) := (averagedIndicator_finite_energy hA (hθ k)).1
  refine ⟨⟨fun k => ⟨hs k, averagedGaussianIndicator_mem_unitInterval hA (θ k),
    (averagedIndicator_finite_energy hA (hθ k)).2⟩, ?_⟩, fun k => ?_⟩
  · exact (tendsto_integral_abs_averagedGaussianIndicator_sub_indicator hA).comp htend
  · exact lintegral_gradient_le_surfaceArea_of_variation_le hA
      (fun x => ((hs k).differentiable (by simp) x).hasFDerivAt)
      ((hs k).continuous_fderiv (by simp))
      (averagedGaussianIndicator_mem_unitInterval hA (θ k))
      (averagedGaussianIndicator_rotation_variation_le hA (θ k))

/-- The relaxed gradient definition equals the existing rotation-limit area.
[OD14, Def. 11.48; equation (11.14)]

**Proof sketch.** Rotation variation of every smooth approximant is bounded by
its gradient integral. Pass to its L¹ limit for one inequality. For the reverse
inequality use the existing Gaussian-averaged indicators and their variation bound. -/
theorem relaxedGaussianSurfaceArea_eq {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : MeasurableSet A) : relaxedGaussianSurfaceArea A = gaussianSurfaceArea A := (by
  apply le_antisymm
  · let θ (k : ℕ) : ℝ := (Real.pi / 4) / ((k : ℝ) + 1)
    have hθ (k : ℕ) : θ k ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
      refine ⟨by dsimp [θ]; positivity, ?_⟩
      calc
        θ k ≤ Real.pi / 4 := by
          dsimp [θ]
          exact div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg k))
        _ < Real.pi / 2 := by linarith [Real.pi_pos]
    have hθlim : Tendsto θ atTop (𝓝 0) := by
      simpa only [θ, Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_const_div_atTop_nhds_zero_nat (Real.pi / 4)).comp (tendsto_add_atTop_nat 1)
    obtain ⟨happrox, hbound⟩ := averagedIndicator_approximation hA θ hθ hθlim
    unfold relaxedGaussianSurfaceArea
    refine (iInf_le_of_le _ (iInf_le_of_le happrox ?_))
    exact (liminf_le_liminf (Eventually.of_forall hbound)).trans_eq (liminf_const _)
  · exact le_iInf fun f => le_iInf fun hf => surfaceArea_le_liminf_gradient hA hf
)

/-- Existing Gaussian-averaged indicators attain the relaxed perimeter along any
positive interior angle sequence tending to zero, including infinite area.
[OD14, Def. 11.48, attainment discussion]

**Proof sketch.** The existing indicator approximation gives L¹ convergence.
Kernel smoothing supplies smoothness and L² derivatives. The variation bound
controls the upper limit, while relaxation lower semicontinuity controls the lower. -/
theorem averagedGaussianIndicator_attains_surfaceArea {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : MeasurableSet A) (θ : ℕ → ℝ)
    (hθ : ∀ m, θ m ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (htend : Tendsto θ atTop (𝓝 0)) :
    IsSurfaceApproximatingSequence A (fun m => averagedGaussianIndicator A (θ m)) ∧
      Tendsto (fun m => ∫⁻ x,
        ENNReal.ofReal (gaussianGradientLength (averagedGaussianIndicator A (θ m)) x)
        ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure))
        atTop (𝓝 (gaussianSurfaceArea A)) := (by
  obtain ⟨happrox, hbound⟩ := averagedIndicator_approximation hA θ hθ htend
  exact ⟨happrox, tendsto_of_le_liminf_of_limsup_le
    (surfaceArea_le_liminf_gradient hA happrox)
    ((limsup_le_limsup (Eventually.of_forall hbound)).trans_eq (limsup_const _))⟩
)

/-- Symmetric Minkowski content agrees with rotation area for a finite disjoint
union of closed full-dimensional convex sets. [OD14, §11.4, discussion of (11.13)]
This makes the source's informal sufficiently regular union class precise as a
finite union, as agreed with the maintainer. Arbitrary infinite unions require
additional regularity and can violate the frontier-content formula.

**Proof sketch.** Partition the frontier tube and the rotation crossings
among the components. On each ray the convex gauge gives the first-order
tube width and crossing displacement. Gaussian integration and the
absolute-direction moment identify their limits. -/
theorem gaussianMinkowskiContent_eq_of_finite_convex_union {n m : ℕ}
    (C : Fin m → Set (Fin n → ℝ)) (hclosed : ∀ j, IsClosed (C j))
    (hconvex : ∀ j, Convex ℝ (C j)) (hinterior : ∀ j, (interior (C j)).Nonempty)
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j))) :
    gaussianMinkowskiContent (⋃ j, C j) = gaussianSurfaceArea (⋃ j, C j) := (by
  by_cases hn : 0 < n
  · exact (ConvexSurface.tendsto_gaussian_convex_union_frontier hn C hclosed hconvex
      hinterior hdisjoint).liminf_eq
  · have he : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    rcases (⋃ j, C j).eq_empty_or_nonempty with hA | ⟨x, hx⟩
    · simp [hA, gaussianMinkowskiContent, gaussianSurfaceArea, rotationSensitivity_eq,
        EMetric.infEdist_empty, liminf_const]
    · have hA : (⋃ j, C j) = Set.univ := Set.eq_univ_of_forall fun y => by
        have hy : y = x := funext fun i => Fin.elim0 i
        exact hy.symm ▸ hx
      simp [hA, gaussianMinkowskiContent, gaussianSurfaceArea, rotationSensitivity_eq,
        EMetric.infEdist_empty, liminf_const]
)

/-- On a compactly supported smooth function, the derivative is bounded and
Lipschitz because both its first and second derivatives have compact support. -/
private lemma gaussian_bobkov_of_compact_support {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hs : HasCompactSupport f)
    (hrange : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    closedGaussianProfile (∫ x, f x ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure)) ≤
      ∫ x, Real.sqrt (closedGaussianProfile (f x) ^ 2 +
        ∑ i : Fin n, (fderiv ℝ f x (Pi.single i 1)) ^ 2)
        ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure) := by
  have hDf := hf.fderiv_right (m := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  obtain ⟨M, hM⟩ := (hs.fderiv ℝ).exists_bound_of_continuous hDf.continuous
  obtain ⟨C, hC⟩ := ((hs.fderiv ℝ).fderiv ℝ).exists_bound_of_continuous
    (hDf.continuous_fderiv (by norm_num))
  let K : ℝ≥0 := ⟨C, (norm_nonneg _).trans (hC 0)⟩
  exact gaussian_bobkov_smooth hrange
    (fun x => (hf.differentiable (by norm_num) x).hasFDerivAt)
    (lipschitzWith_of_nnnorm_fderiv_le (hDf.differentiable (by norm_num))
      (C := K) (fun x => by
        change (‖fderiv ℝ (fderiv ℝ f) x‖₊ : ℝ) ≤ (K : ℝ)
        exact hC x)) M hM

/-- The derivative of a cutoff times a unit-interval function is controlled by
the original derivative plus the cutoff derivative. -/
private lemma cutoff_partial_bound {n : ℕ} {f χ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hχ : DifferentiableAt ℝ χ x)
    (hf₀ : f x ∈ Set.Icc (0 : ℝ) 1) (hχ₀ : χ x ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) {C : ℝ} (hC : ‖fderiv ℝ χ x (Pi.single i 1)‖ ≤ C) :
    ‖fderiv ℝ (χ * f) x (Pi.single i 1)‖ ≤ ‖fderiv ℝ f x (Pi.single i 1)‖ + C := by
  rw [fderiv_mul hχ hf, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply]
  refine (norm_add_le _ _).trans ?_
  simp only [smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hf₀.1,
    abs_of_nonneg hχ₀.1] at *
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hχ₀.2)
    ((mul_le_of_le_one_left (abs_nonneg _) hf₀.2).trans hC)

/-- Gaussian Bobkov holds for smooth unit-interval functions with finite L²
coordinate derivatives. [OD14, §11.4, Gaussian form of (11.15)]
This extends the existing bounded-Lipschitz-derivative theorem to the source's
finite-energy setting.

**Proof sketch.** Multiply by smooth compactly supported cutoffs tending to
one, then apply smooth Bobkov to the products. The cutoff derivatives tend to
zero and are uniformly bounded. The original square-integrable partials
and the bounded profile give an integrable majorant for dominated convergence. -/
theorem gaussian_bobkov_finite_energy {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hrange : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hgrad : ∀ i : Fin n, MemLp (fun x => (fderiv ℝ f x) (Pi.single i 1))
      2 (Measure.pi fun _ : Fin n => standardGaussianMeasure)) :
    closedGaussianProfile (∫ x, f x ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure)) ≤
      ∫ x, Real.sqrt (closedGaussianProfile (f x) ^ 2 + gaussianGradientLength f x ^ 2)
        ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure) := (by
  letI : IsProbabilityMeasure standardGaussianMeasure := by
    unfold standardGaussianMeasure
    infer_instance
  let μ := Measure.pi fun _ : Fin n => standardGaussianMeasure
  obtain ⟨χ, C, _, hχ, hχlim, hχder, hχbound⟩ := exists_gaussian_smooth_cutoff_sequence n
  let g : ℕ → (Fin n → ℝ) → ℝ := fun k => χ k * f
  have hg k : ContDiff ℝ (↑(⊤ : ℕ∞)) (g k) := (hχ k).1.mul hf
  have hgr k x : g k x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ((hχ k).2.2.1 x).1 (hrange x).1,
      mul_le_one₀ ((hχ k).2.2.1 x).2 (hrange x).1 (hrange x).2⟩
  let D (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :=
    fderiv ℝ u x (Pi.single i 1)
  let J (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :=
    Real.sqrt (closedGaussianProfile (u x) ^ 2 + ∑ i, D u x i ^ 2)
  have hglim x : Tendsto (fun k => g k x) atTop (𝓝 (f x)) := by
    simpa only [g, Pi.mul_apply, one_mul] using (hχlim x).mul tendsto_const_nhds
  have hDlim x i : Tendsto (fun k => D (g k) x i) atTop (𝓝 (D f x i)) := by
    simp only [D, g, fderiv_mul ((hχ _).1.differentiable (by norm_num) _)
      (hf.differentiable (by norm_num) _), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    simpa only [one_mul, mul_zero, add_zero] using
      ((hχlim x).mul (tendsto_const_nhds (x := D f x i))).add
        ((tendsto_const_nhds (x := f x)).mul (hχder x i))
  have hJlim x : Tendsto (fun k => J (g k) x) atTop (𝓝 (J f x)) :=
    (Real.continuous_sqrt.tendsto _).comp
      (((continuous_closedGaussianProfile.tendsto _).comp (hglim x)).pow 2 |>.add
        (tendsto_finset_sum Finset.univ fun i _ => (hDlim x i).pow 2))
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := closedGaussianProfile) (s := Set.Icc (0 : ℝ) 1)
    continuous_closedGaussianProfile.continuousOn
  have hmean : Tendsto (fun k => ∫ x, g k x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun k => (hg k).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun k => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hgr k x).1]
        exact (hgr k x).2)
      (integrable_const _) (Eventually.of_forall hglim)
  have hright : Tendsto (fun k => ∫ x, J (g k) x ∂μ) atTop (𝓝 (∫ x, J f x ∂μ)) := by
    let b (x : Fin n → ℝ) := 1 + P ^ 2 + ∑ i, (2 * D f x i ^ 2 + 2 * C ^ 2)
    refine tendsto_integral_filter_of_dominated_convergence b
      (Eventually.of_forall fun k => ?_)
      (Eventually.of_forall fun k => Eventually.of_forall fun x => ?_)
      ((integrable_const _).add (integrable_finset_sum _ fun i _ => ?_))
      (Eventually.of_forall hJlim)
    · have hD i : Continuous (fun x => D (g k) x i) :=
        ((hg k).continuous_fderiv (by norm_num)).clm_apply continuous_const
      exact ((continuous_closedGaussianProfile.comp (hg k).continuous).pow 2 |>.add
        (continuous_finset_sum _ fun i _ => (hD i).pow 2) |>.sqrt).aestronglyMeasurable
    · simp only [J, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by dsimp [b]; positivity, ?_⟩
      have hb :
          closedGaussianProfile (g k x) ^ 2 + ∑ i, D (g k) x i ^ 2 ≤ b x - 1 := by
        dsimp [b]
        have hp := hP (g k x) (hgr k x)
        rw [Real.norm_eq_abs] at hp
        have hp2 := sq_le_sq.mpr (hp.trans (le_abs_self P))
        have hd : ∑ i, D (g k) x i ^ 2 ≤ ∑ i, (2 * D f x i ^ 2 + 2 * C ^ 2) := by
          apply Finset.sum_le_sum
          intro i _
          have h := cutoff_partial_bound (hf.differentiable (by norm_num) x)
            ((hχ k).1.differentiable (by norm_num) x) (hrange x) ((hχ k).2.2.1 x)
            i (hχbound k x i)
          change ‖D (g k) x i‖ ≤ ‖D f x i‖ + C at h
          simp only [Real.norm_eq_abs] at h
          have hsq := sq_le_sq.mpr (h.trans (le_abs_self _))
          nlinarith only [hsq, sq_abs (D f x i), sq_nonneg (|D f x i| - C)]
        linarith
      nlinarith only [hb, sq_nonneg (b x - 1 / 2)]
    · have hint : Integrable (fun x => D f x i ^ 2) μ := by
        simpa only [D, Real.norm_eq_abs, sq_abs] using
          (hgrad i).integrable_norm_pow (p := 2) (by decide)
      exact (hint.const_mul 2).add (integrable_const _)
  have hle := le_of_tendsto_of_tendsto ((continuous_closedGaussianProfile.tendsto _).comp hmean)
    hright (Eventually.of_forall fun k =>
      gaussian_bobkov_of_compact_support (hg k) ((hχ k).2.1.mul_right) (hgr k))
  simpa only [μ, J, D, gaussianGradientLength, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    using hle
)

end BooleanAnalysis.GaussianSpace
