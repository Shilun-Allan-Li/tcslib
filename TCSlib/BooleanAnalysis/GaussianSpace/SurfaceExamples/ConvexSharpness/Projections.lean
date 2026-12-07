/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.GaussianSpace.Noise
import TCSlib.BooleanAnalysis.ThresholdFunctions.Gaussian.Stein

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Gaussian projection estimates for random supporting halfspaces

## Main definitions

We use the existing standard Gaussian measure and the coordinate scalar product.

## Main results

Projections onto two nonzero vectors follow a scaled bivariate Gaussian law.
A rectangle in independent scalar Gaussian coordinates lower-bounds the
probability of crossing one halfspace under a short rotation. Upper Mills bounds
control the probability of rejection at either endpoint.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.1.
-/

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal

namespace BooleanAnalysis.GaussianSpace

open ThresholdFunctions

local instance : IsProbabilityMeasure standardGaussianMeasure :=
  inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))

local notation "γ" => (Measure.pi fun _ : Fin _ => standardGaussianMeasure)

local notation "dot" => (fun a x => ∑ i, a i * x i)

/-- A bounded increase in the squared argument loses only a fixed density factor. -/
private lemma gaussianPDF_comparison {x y K : ℝ} (h : x ^ 2 ≤ y ^ 2 + 2 * K) :
    Real.exp (-K) * standardGaussianPDF y ≤ standardGaussianPDF x := by
  rw [standardGaussianPDF_eq]
  calc
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2 - K) := by
      rw [Real.exp_sub, Real.exp_neg]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

/-- The Gaussian mass of a positive interval is at least its length times
the density at its right endpoint. -/
private lemma gaussianMeasure_Icc_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ENNReal.ofReal ((b - a) * standardGaussianPDF b) ≤
      standardGaussianMeasure (Set.Icc a b) := by
  rw [standardGaussianMeasure_eq,
    gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  apply ENNReal.ofReal_le_ofReal
  change (b - a) * standardGaussianPDF b ≤ ∫ x in Set.Icc a b, standardGaussianPDF x
  have heq :
      (∫ _x in Set.Icc a b, standardGaussianPDF b) = (b - a) * standardGaussianPDF b := by
    simp [MeasureTheory.integral_const, measureReal_def, Real.volume_Icc, hab]
  rw [← heq]
  apply setIntegral_mono_on (integrableOn_const (measure_Icc_lt_top.ne))
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc
  intro x hx
  have h := gaussianPDF_comparison (K := 0) (x := x) (y := b) (by
    have hxa : a ≤ x := hx.1
    have hxb : x ≤ b := hx.2
    have hsq := mul_nonneg (sub_nonneg.mpr hxb) (by linarith : 0 ≤ b + x)
    nlinarith)
  simpa only [neg_zero, Real.exp_zero, one_mul] using h

/-- The upper Mills estimate in upper-tail form. -/
private lemma gaussianMeasure_Ioi_le {u : ℝ} (hu : 0 < u) :
    standardGaussianMeasure (Set.Ioi u) ≤ ENNReal.ofReal (standardGaussianPDF u / u) := by
  have h := standardGaussianCDF_le_mills (neg_neg_of_pos hu)
  rw [standardGaussianCDF_neg, standardGaussianPDF_neg, neg_neg] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  rwa [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_sub_of_le (prob_le_one) (by simp), ENNReal.toReal_one,
    ← standardGaussianCDF_eq]

local notation "Q" => (fun x => ∑ i, x i ^ 2)

local notation "μ₁" => standardGaussianMeasure

/-- The two Gaussian projections with positive norms are the scaled correlated
standard pair given by their normalized coefficient inner product.
[OD14, Fact 11.7]

**Proof sketch.** Normalize each coefficient vector. Apply the existing unit
projection law and map the two coordinates by their original scales. -/
lemma gaussian_projection_pair_law_scaled {n : ℕ} (x y : Fin n → ℝ) {A B ρ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hx : Q x = A ^ 2) (hy : Q y = B ^ 2)
    (hxy : dot x y = ρ * (A * B)) :
    (γ : Measure (Fin n → ℝ)).map (fun a => (dot a x, dot a y)) =
      ((μ₁).prod μ₁).map (fun a => (A * a.1, B * (ρ * a.1 + Real.sqrt (1 - ρ ^ 2) * a.2))) := by
  let a (i : Fin n) := A⁻¹ * x i
  let b (i : Fin n) := B⁻¹ * y i
  have hnorm {v : Fin n → ℝ} {c : ℝ} (hc : c ≠ 0) (hv : Q v = c ^ 2) :
      (∑ i, (c⁻¹ * v i) ^ 2) = 1 := by
    simp_rw [mul_pow]
    change (∑ i, v i ^ 2) = c ^ 2 at hv
    rw [← Finset.mul_sum, hv, ← mul_pow, inv_mul_cancel₀ hc, one_pow]
  have hab : dot a b = ρ := by
    calc
      _ = A⁻¹ * B⁻¹ * dot x y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by dsimp only [a, b]; ring
      _ = _ := by rw [hxy]; field_simp
  have h := gaussian_projection_pair_law a b (hnorm hA.ne' hx) (hnorm hB.ne' hy) ρ hab
  have heq (z : Fin n → ℝ) {v : Fin n → ℝ} {c : ℝ} (hc : c ≠ 0) :
      c * (∑ i, (c⁻¹ * v i) * z i) = dot z v := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, mul_comm]
  have hscale : Measurable (fun z : ℝ × ℝ => (A * z.1, B * z.2)) := by fun_prop
  have hleft : Measurable (fun z : Fin n → ℝ => (dot a z, dot b z)) := by fun_prop
  have hright : Measurable (fun z : ℝ × ℝ => (z.1, ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2)) :=
    by fun_prop
  have hh := congrArg (Measure.map (fun z : ℝ × ℝ => (A * z.1, B * z.2))) h
  rw [Measure.map_map hscale hleft, Measure.map_map hscale hright] at hh
  simpa only [Function.comp_def, a, b, heq _ hA.ne', heq _ hB.ne'] using hh

namespace ConvexSharpness

/-- When the variance scale is within order `r⁻²` of one, the squares of
the standardized threshold and original threshold differ by a constant. -/
private lemma gaussian_threshold_sq_diff {r A : ℝ} (hA : (1 / 2 : ℝ) ≤ A)
    (hvar : |r ^ 2 * (A ^ 2 - 1)| ≤ 8) :
    |(r / A) ^ 2 - r ^ 2| ≤ 32 := by
  have hApos : 0 < A := by linarith
  rw [div_pow, show r ^ 2 / A ^ 2 - r ^ 2 =
    (r ^ 2 - r ^ 2 * A ^ 2) / A ^ 2 by field_simp, abs_div, abs_of_pos (sq_pos_of_pos hApos)]
  apply (div_le_iff₀ (sq_pos_of_pos hApos)).mpr
  have heq : r ^ 2 - r ^ 2 * A ^ 2 = -(r ^ 2 * (A ^ 2 - 1)) := by ring
  rw [heq, abs_neg]
  exact hvar.trans (by nlinarith)

/-- A threshold whose squared standardized value differs by a bounded amount
has tail probability at most a constant times `φ(r)/r`.

**Proof sketch.** Apply the upper Mills estimate. The squared-threshold
comparison bounds the ratio of the two densities, and the scale bound
controls the ratio of the denominators. -/
private lemma gaussian_scalar_tail_le {r A : ℝ} (hr : 0 < r)
    (hA : A ∈ Set.Icc (1 / 2 : ℝ) 2) (hvar : |r ^ 2 * (A ^ 2 - 1)| ≤ 8) :
    μ₁ (Set.Ioi (r / A)) ≤ ENNReal.ofReal (2 * Real.exp 16 * (standardGaussianPDF r / r)) := by
  have hApos : 0 < A := by linarith [hA.1]
  refine (gaussianMeasure_Ioi_le (div_pos hr hApos)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hpdf : standardGaussianPDF (r / A) ≤ Real.exp 16 * standardGaussianPDF r := by
    have hpdf' := gaussianPDF_comparison (K := 16) (x := r) (y := r / A) (by
      linarith [(abs_le.mp (gaussian_threshold_sq_diff hA.1 hvar)).1])
    have hpos := Real.exp_pos (16 : ℝ)
    have heq : Real.exp 16 * Real.exp (-16) = 1 := by rw [← Real.exp_add]; norm_num
    simpa only [← mul_assoc, heq, one_mul] using
      mul_le_mul_of_nonneg_left hpdf' hpos.le
  rw [div_div_eq_mul_div]
  apply (div_le_iff₀ hr).mpr
  rw [mul_assoc, mul_assoc, div_mul_cancel₀ _ hr.ne', ← mul_assoc]
  calc
    _ ≤ Real.exp 16 * standardGaussianPDF r * A :=
      mul_le_mul_of_nonneg_right hpdf hApos.le
    _ ≤ Real.exp 16 * standardGaussianPDF r * 2 :=
      mul_le_mul_of_nonneg_left hA.2 (mul_nonneg (Real.exp_pos _).le (standardGaussianPDF_pos _).le)
    _ = _ := by ring

/-- A standard pair with modest regression and a positive velocity in a fixed
window crosses the prescribed threshold when its first score is just below it.

**Proof sketch.** The first score lies within `2/r` of the threshold. The
cosine loss is at most `1/r` and the regression term costs at most another
`1/r`. On the velocity window, the independent score adds at least `8/r`. -/
private lemma scalar_cross_of_rectangle {r A B ρ u v : ℝ} (hr : 256 ≤ r)
    (hA : A ∈ Set.Icc (1 / 2 : ℝ) 2) (hB : B ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hρ : |ρ| ≤ 64 / r ^ 2)
    (hu : u ∈ Set.Icc (r / A - r⁻¹) (r / A)) (hv : v ∈ Set.Icc (32 : ℝ) 33) :
    let θ := Real.arcsin (r⁻¹)
    A * u ≤ r ∧
      r < Real.cos θ * (A * u) +
        Real.sin θ * (B * (ρ * u + Real.sqrt (1 - ρ ^ 2) * v)) := by
  have hrpos : 0 < r := by linarith
  have hir : 0 < r⁻¹ := inv_pos.mpr hrpos
  have hir_le : r⁻¹ ≤ 1 / 256 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 256) hr
  have hApos : 0 < A := by linarith [hA.1]
  have hBpos : 0 < B := by linarith [hB.1]
  have hdiv : A * (r / A) = r := by field_simp
  have huA : A * u ≤ r := by
    exact (mul_le_mul_of_nonneg_left hu.2 hApos.le).trans_eq hdiv
  have hlowu : r - 2 * r⁻¹ ≤ A * u := by
    have h := mul_le_mul_of_nonneg_left hu.1 hApos.le
    rw [mul_sub, hdiv] at h
    linarith [mul_le_mul_of_nonneg_right hA.2 hir.le]
  have hupos : 0 ≤ u := by
    apply (mul_nonneg_iff_of_pos_left hApos).mp
    linarith
  have hupper : u ≤ 2 * r := by
    apply hu.2.trans
    apply (div_le_iff₀ hApos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hA.1 hrpos.le]
  have habs : |ρ| ≤ 1 / 2 := by
    apply hρ.trans
    apply (div_le_iff₀ (sq_pos_of_pos hrpos)).mpr
    nlinarith
  have hρsq : ρ ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs ρ]
    nlinarith [mul_nonneg (sub_nonneg.mpr habs) (by positivity : 0 ≤ (1 / 2 : ℝ) + |ρ|)]
  have hroot : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ρ ^ 2) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hboost : 8 ≤ B * (Real.sqrt (1 - ρ ^ 2) * v) := by
    have hv32 : (32 : ℝ) ≤ v := hv.1
    have hinner := mul_le_mul hroot hv32 (by norm_num) (Real.sqrt_nonneg _)
    exact (show (8 : ℝ) = (1 / 2) * ((1 / 2) * 32) by norm_num).le.trans
      (mul_le_mul hB.1 hinner (by norm_num) hBpos.le)
  have hreg : -(1 : ℝ) ≤ B * (ρ * u) := by
    have hbound : B * (|ρ| * u) ≤ 1 := by
      calc
        _ ≤ 2 * (64 / r ^ 2 * (2 * r)) :=
          mul_le_mul hB.2 (mul_le_mul hρ hupper hupos (by positivity))
            (by positivity) (by norm_num)
        _ = 256 / r := by field_simp; norm_num
        _ ≤ 1 := (div_le_one hrpos).mpr hr
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (neg_abs_le ρ) hupos)
      hBpos.le]
  have hcos : 1 - (r⁻¹)^2 ≤ Real.cos (Real.arcsin r⁻¹) := by
    rw [Real.cos_arcsin]
    have h01 : 1 - (r⁻¹)^2 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · nlinarith
      · nlinarith
    exact (Real.le_sqrt h01.1 h01.1).mpr (by
      nlinarith [mul_nonneg h01.1 (sub_nonneg.mpr h01.2)])
  have hsin : Real.sin (Real.arcsin r⁻¹) = r⁻¹ :=
    Real.sin_arcsin (by linarith) (by linarith)
  have hslow : r - 3 * r⁻¹ ≤ Real.cos (Real.arcsin r⁻¹) * (A * u) := by
    have h := mul_le_mul_of_nonneg_right hcos (mul_nonneg hApos.le hupos)
    have h' := mul_le_mul_of_nonneg_left huA (sq_nonneg (r⁻¹))
    have hid : (r⁻¹) ^ 2 * r = r⁻¹ := by field_simp
    rw [hid] at h'
    nlinarith
  refine ⟨huA, ?_⟩
  rw [hsin, mul_add B]
  have hfast : 7 * r⁻¹ ≤ r⁻¹ * (B * (ρ * u) + B * (Real.sqrt (1 - ρ ^ 2) * v)) := by
    rw [mul_comm 7]
    exact mul_le_mul_of_nonneg_left (by linarith) hir.le
  linarith

/-- A Gaussian projection close to the threshold crosses it with probability
at least a fixed positive multiple of `φ(r)/r`.

**Proof sketch.** The crossing event contains a rectangle. The product law
gives its probability by multiplying the interval masses. Bound the first
interval's mass below using its right-end density and compare that density
to `φ(r)`. -/
private lemma gaussian_scalar_cross_ge {r A B ρ : ℝ} (hr : 256 ≤ r)
    (hA : A ∈ Set.Icc (1 / 2 : ℝ) 2) (hB : B ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hvar : |r ^ 2 * (A ^ 2 - 1)| ≤ 8) (hρ : |ρ| ≤ 64 / r ^ 2) :
    let θ := Real.arcsin (r⁻¹)
    ENNReal.ofReal (Real.exp (-16) * standardGaussianPDF 33 * (standardGaussianPDF r / r)) ≤
      ((μ₁).prod μ₁) {z : ℝ × ℝ | A * z.1 ≤ r ∧
        r < Real.cos θ * (A * z.1) +
          Real.sin θ * (B * (ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2))} := by
  let u := r / A
  have hrpos : 0 < r := by linarith
  have hApos : 0 < A := by linarith [hA.1]
  have hgap : 0 ≤ u - r⁻¹ := by
    dsimp only [u]
    rw [← one_div, sub_nonneg]
    exact (div_le_div_iff₀ hrpos hApos).mpr
      (by nlinarith [hA.2, sq_nonneg (r - 256)])
  have hpdf : Real.exp (-16) * standardGaussianPDF r ≤ standardGaussianPDF u :=
    gaussianPDF_comparison (K := 16) (by
      dsimp only [u]
      linarith [(abs_le.mp (gaussian_threshold_sq_diff hA.1 hvar)).2])
  have hrect : (Set.Icc (u - r⁻¹) u) ×ˢ (Set.Icc (32 : ℝ) 33) ⊆
      {z : ℝ × ℝ | A * z.1 ≤ r ∧ r < Real.cos (Real.arcsin r⁻¹) * (A * z.1) +
        Real.sin (Real.arcsin r⁻¹) * (B * (ρ * z.1 + Real.sqrt (1 - ρ ^ 2) * z.2))} :=
    fun _ hz => scalar_cross_of_rectangle hr hA hB hρ hz.1 hz.2
  refine le_trans ?_ (measure_mono hrect)
  rw [Measure.prod_prod]
  have h₁ := gaussianMeasure_Icc_ge hgap
    (sub_le_self u (inv_nonneg.mpr hrpos.le))
  have h₂ := gaussianMeasure_Icc_ge (by norm_num : (0 : ℝ) ≤ 32)
    (by norm_num : (32 : ℝ) ≤ 33)
  refine le_trans ?_ (mul_le_mul' h₁ h₂)
  rw [← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr (sub_le_self u
    (inv_nonneg.mpr hrpos.le))) (standardGaussianPDF_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_right hpdf
    (mul_nonneg (inv_nonneg.mpr hrpos.le) (standardGaussianPDF_pos 33).le)
  linarith [show Real.exp (-16) * standardGaussianPDF 33 * (standardGaussianPDF r / r) =
      (Real.exp (-16) * standardGaussianPDF r) * (r⁻¹ * standardGaussianPDF 33) by ring,
    show (u - (u - r⁻¹)) * standardGaussianPDF u *
      ((33 - 32) * standardGaussianPDF 33) = standardGaussianPDF u *
        (r⁻¹ * standardGaussianPDF 33) by ring]

/-- Expanding the projection along a rotated endpoint commutes with rotation. -/
private lemma dot_rotation {n : ℕ} (a x y : Fin n → ℝ) (θ : ℝ) :
    dot a (fun i => Real.cos θ * x i + Real.sin θ * y i) =
      Real.cos θ * dot a x + Real.sin θ * dot a y := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A single Gaussian projection at a positive threshold has the scalar
Gaussian upper tail at the threshold divided by the norm of its coefficients.

**Proof sketch.** Apply the projection pair law to two copies of the same
vector and take the first marginal. Its upper-tail preimage is a rectangle
with unrestricted second coordinate. -/
private lemma gaussian_projection_tail {n : ℕ} (x : Fin n → ℝ) {r A : ℝ}
    (hA : 0 < A) (hx : Q x = A ^ 2) :
    (γ : Measure (Fin n → ℝ)) {a | r < dot a x} = μ₁ (Set.Ioi (r / A)) := by
  have hxx : dot x x = 1 * (A * A) := by
    simpa only [pow_two, one_mul] using hx
  have hlaw := gaussian_projection_pair_law_scaled x x hA hA hx hx hxx
  let E : Set (ℝ × ℝ) := {w | r < w.1}
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_fst
  have hlhs : Measurable (fun a : Fin n → ℝ => (dot a x, dot a x)) := by fun_prop
  have hrhs : Measurable (fun w : ℝ × ℝ =>
      (A * w.1, A * ((1 : ℝ) * w.1 + Real.sqrt (1 - 1 ^ 2) * w.2))) := by fun_prop
  have h := congrArg (fun μ : Measure (ℝ × ℝ) => μ E) hlaw
  dsimp only at h
  rw [Measure.map_apply hlhs hE, Measure.map_apply hrhs hE] at h
  refine h.trans ?_
  rw [show (fun w : ℝ × ℝ =>
      (A * w.1, A * ((1 : ℝ) * w.1 + Real.sqrt (1 - 1 ^ 2) * w.2))) ⁻¹' E =
      (Set.Ioi (r / A)) ×ˢ Set.univ by
    ext w
    change (r < A * w.1) ↔ (r / A < w.1 ∧ True)
    rw [and_true, div_lt_iff₀ hA, mul_comm]]
  rw [Measure.prod_prod, measure_univ, mul_one]

/-- Under the bounded regression and marginal variance hypotheses, a single
sampled normal excludes only the second endpoint with the stated probability.

**Proof sketch.** Use the joint projection law for the original input and
rotation velocity. Expand the rotated score as a linear combination of those
two projections, then apply the rectangle estimate. -/
lemma gaussian_projection_cross_ge {n : ℕ} (x y : Fin n → ℝ) {r A B ρ : ℝ}
    (hr : 256 ≤ r) (hA : A ∈ Set.Icc (1 / 2 : ℝ) 2) (hB : B ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hx : Q x = A ^ 2) (hy : Q y = B ^ 2) (hxy : dot x y = ρ * (A * B))
    (hvar : |r ^ 2 * (A ^ 2 - 1)| ≤ 8) (hρ : |ρ| ≤ 64 / r ^ 2) :
    let θ := Real.arcsin (r⁻¹)
    ENNReal.ofReal (Real.exp (-16) * standardGaussianPDF 33 * (standardGaussianPDF r / r)) ≤
      (γ : Measure (Fin n → ℝ))
        {a | dot a x ≤ r ∧ r < dot a (fun i => Real.cos θ * x i + Real.sin θ * y i)} := by
  let θ := Real.arcsin (r⁻¹)
  have hApos : 0 < A := by linarith [hA.1]
  have hBpos : 0 < B := by linarith [hB.1]
  let E : Set (ℝ × ℝ) := {w | w.1 ≤ r ∧ r < Real.cos θ * w.1 + Real.sin θ * w.2}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const (by
        show Measurable (fun w : ℝ × ℝ => Real.cos θ * w.1 + Real.sin θ * w.2)
        fun_prop))
  have hlhs : Measurable (fun a : Fin n → ℝ => (dot a x, dot a y)) := by fun_prop
  have hrhs : Measurable (fun w : ℝ × ℝ =>
      (A * w.1, B * (ρ * w.1 + Real.sqrt (1 - ρ ^ 2) * w.2))) := by fun_prop
  have h := congrArg (fun μ : Measure (ℝ × ℝ) => μ E)
    (gaussian_projection_pair_law_scaled x y hApos hBpos hx hy hxy)
  dsimp only at h
  rw [Measure.map_apply hlhs hE, Measure.map_apply hrhs hE] at h
  change (γ : Measure (Fin n → ℝ))
    {a | dot a x ≤ r ∧ r < Real.cos θ * dot a x + Real.sin θ * dot a y} = _ at h
  change _ ≤ (γ : Measure (Fin n → ℝ))
    {a | dot a x ≤ r ∧ r < dot a (fun i => Real.cos θ * x i + Real.sin θ * y i)}
  simp_rw [dot_rotation]
  rw [h]
  exact gaussian_scalar_cross_ge hr hA hB hvar hρ

/-- If both marginal variances are close to one, the probability of both
endpoint scores lying below threshold is at least one minus the sum of their
Gaussian upper tail bounds.

**Proof sketch.** The complementary event is the union of the two threshold
exceedances. Bound each via the scalar Gaussian projection and Mills estimate,
then subtract the union bound from one. -/
lemma gaussian_projection_both_ge {n : ℕ} (x y : Fin n → ℝ) {r A B : ℝ}
    (hr : 0 < r) (hA : A ∈ Set.Icc (1 / 2 : ℝ) 2) (hB : B ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hx : Q x = A ^ 2) (hy : Q y = B ^ 2)
    (hvarA : |r ^ 2 * (A ^ 2 - 1)| ≤ 8) (hvarB : |r ^ 2 * (B ^ 2 - 1)| ≤ 8) :
    1 - ENNReal.ofReal (4 * Real.exp 16 * (standardGaussianPDF r / r)) ≤
      (γ : Measure (Fin n → ℝ)) {a | dot a x ≤ r ∧ dot a y ≤ r} := by
  have hApos : 0 < A := by linarith [hA.1]
  have hBpos : 0 < B := by linarith [hB.1]
  let E : Set (Fin n → ℝ) := {a | r < dot a x} ∪ {a | r < dot a y}
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_const (by fun_prop)).union
      (measurableSet_lt measurable_const (by fun_prop))
  have hEc : Eᶜ = {a : Fin n → ℝ | dot a x ≤ r ∧ dot a y ≤ r} := by
    ext a
    simp only [E, Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, not_or, not_lt]
  have htail (v : Fin n → ℝ) {D : ℝ} (hDpos : 0 < D) (hD : D ∈ Set.Icc (1 / 2 : ℝ) 2)
      (hv : Q v = D ^ 2) (hvar : |r ^ 2 * (D ^ 2 - 1)| ≤ 8) :
      (γ : Measure (Fin n → ℝ)) {a | r < dot a v} ≤
        ENNReal.ofReal (2 * Real.exp 16 * (standardGaussianPDF r / r)) := by
    rw [gaussian_projection_tail v hDpos hv]
    exact gaussian_scalar_tail_le hr hD hvar
  rw [← hEc, measure_compl hE (measure_ne_top _ _), measure_univ]
  apply tsub_le_tsub_left
  apply (measure_union_le _ _).trans
  refine (add_le_add (htail x hApos hA hx hvarA) (htail y hBpos hB hy hvarB)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by have := standardGaussianPDF_pos r; positivity)
    (by have := standardGaussianPDF_pos r; positivity)]
  congr 1
  ring

end ConvexSharpness

end BooleanAnalysis.GaussianSpace
