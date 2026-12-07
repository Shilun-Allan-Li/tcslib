/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.GaussianSpace.GaussianMoments
import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceExamples.ConvexSharpness.Projections
import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceExamples.HalfspaceBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Sharpness of the Gaussian convex surface-area bound

## Contents

* `ConvexSharpness.Projections`: the Gaussian projection and crossing estimates.

## Main definitions

The random convex set is a finite intersection of halfspaces whose normals
are sampled independently from the standard Gaussian law.

## Main results

* `exists_convex_surfaceArea_ge_random`: the universal fourth-root lower bound.

## References

* [Naz03] F. Nazarov, On the maximal perimeter of a convex set in Rn with respect
  to a Gaussian measure, *Geometric Aspects of Functional Analysis* (2003), 169–187.
-/

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal

namespace BooleanAnalysis.GaussianSpace

open ThresholdFunctions

open ConvexSharpness

/-- Independent trials have exactly one exceptional value and otherwise ordinary values
with probability equal to the sum of the equal probabilities of each possible index.

**Proof sketch.** The witness index partitions the event into disjoint
rectangles. Each has probability equal to the exceptional probability times
the ordinary probability to the power `m - 1`. -/
private lemma measure_pi_one_exception {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {m : ℕ} {G B : Set X}
    (hG : MeasurableSet G) (hB : MeasurableSet B) (hGB : Disjoint G B) :
    (Measure.pi fun _ : Fin m => μ)
        {x | ∃ j, x j ∈ B ∧ ∀ k, k ≠ j → x k ∈ G} =
      (m : ℝ≥0∞) * μ B * (μ G) ^ (m - 1) := by
  classical
  let S (j : Fin m) := Set.pi Set.univ (fun k => if k = j then B else G)
  have hS (j : Fin m) (x : Fin m → X) :
      x ∈ S j ↔ x j ∈ B ∧ ∀ k, k ≠ j → x k ∈ G := by
    simp only [S, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h
      exact ⟨by simpa only [if_pos rfl] using h j,
        fun k hk => by simpa only [if_neg hk] using h k⟩
    · rintro ⟨hj, hk⟩ i
      split_ifs with hi
      · simpa only [hi] using hj
      · exact hk i hi
  have heq : {x | ∃ j, x j ∈ B ∧ ∀ k, k ≠ j → x k ∈ G} = ⋃ j, S j := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, hS]
  have hpair : Pairwise (Disjoint on S) := by
    intro j k hjk
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact Set.disjoint_left.mp hGB (((hS k x).mp hy).2 j hjk) ((hS j x).mp hx).1
  rw [heq, measure_iUnion hpair]
  · simp only [S, Measure.pi_pi, tsum_fintype]
    have hprod (j : Fin m) :
        (∏ k : Fin m, μ (if k = j then B else G)) = μ B * (μ G) ^ (m - 1) := by
      rw [← Finset.insert_erase (Finset.mem_univ j), Finset.prod_insert (Finset.notMem_erase _ _)]
      simp only
      congr 1
      calc
        _ = ∏ _k ∈ (Finset.univ : Finset (Fin m)).erase j, μ G := by
          apply Finset.prod_congr rfl
          intro k hk
          rw [if_neg (Finset.ne_of_mem_erase hk)]
        _ = _ := by simp
    simp only [hprod, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_assoc]
  · intro j
    exact MeasurableSet.pi (Set.to_countable _) fun k _ => by split_ifs <;> assumption

/-- If the sections of an event above a set of second coordinates all have measure at
least `p`, then some first coordinate has an event section of measure at least
`q`, for any `q < p * ν S`.

**Proof sketch.** Integrate the section measures in both orders. Lower-bound the
integral over the second coordinate by the constant `p` on `S`. -/
private lemma exists_large_section {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [SFinite ν]
    {E : Set (X × Y)} {S : Set Y} (hE : MeasurableSet E) (hS : MeasurableSet S)
    {p q : ℝ≥0∞} (hq : q < p * ν S)
    (hp : ∀ y ∈ S, p ≤ μ ((fun x => (x, y)) ⁻¹' E)) :
    ∃ x : X, q ≤ ν ((Prod.mk x) ⁻¹' E) := by
  by_contra h
  push_neg at h
  refine (not_le_of_gt hq) (le_trans (b := (μ.prod ν) E) ?_ ?_)
  · rw [Measure.prod_apply_symm hE]
    calc
      _ = (∫⁻ y, S.indicator (fun _ => p) y ∂ν) := by
        rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := lintegral_mono fun y => by
        by_cases hy : y ∈ S
        · simpa only [Set.indicator_of_mem hy] using hp y hy
        · simp only [Set.indicator_of_notMem hy, zero_le]
  · rw [Measure.prod_apply hE]
    simpa only [lintegral_const, measure_univ, mul_one] using
      (lintegral_mono (fun x => (h x).le) :
        (∫⁻ x, ν ((Prod.mk x) ⁻¹' E) ∂μ) ≤ ∫⁻ _x, q ∂μ)

local instance : IsProbabilityMeasure standardGaussianMeasure :=
  inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))

local notation "γ" => (Measure.pi fun _ : Fin _ => standardGaussianMeasure)

local notation "dot" => (fun a x => ∑ i, a i * x i)

/-- A finite intersection of closed linear halfspaces is closed and convex. -/
private lemma closed_convex_halfspace_intersection {n m : ℕ} (a : Fin m → Fin n → ℝ) (t : ℝ) :
    IsClosed {x : Fin n → ℝ | ∀ j, dot (a j) x ≤ t} ∧
    Convex ℝ {x : Fin n → ℝ | ∀ j, dot (a j) x ≤ t} := by
  refine ⟨isClosed_halfspace_intersection a (fun _ => t), ?_⟩
  intro x hx y hy b c hb hc hbc j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have heq : (∑ i, a j i * (b * x i + c * y i)) =
      b * dot (a j) x + c * dot (a j) y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq]
  calc
    _ ≤ b * t + c * t :=
      add_le_add (mul_le_mul_of_nonneg_left (hx j) hb) (mul_le_mul_of_nonneg_left (hy j) hc)
    _ = t := by rw [← add_mul, hbc, one_mul]

/-- A lower bound on the probability of exactly one halfspace excluding the second
endpoint and all others containing both yields a convex set with large surface area.

**Proof sketch.** For fixed endpoints the independent normal trials give the
one-exception formula. This event implies disagreement for the intersection of
the sampled halfspaces. Fubini then furnishes a fixed choice of normals whose
rotation sensitivity witnesses the asserted surface area. -/
private lemma exists_convex_surfaceArea_ge_of_trials {n m : ℕ} (t θ : ℝ) (hθ : 0 < θ)
    (S : Set ((Fin n → ℝ) × (Fin n → ℝ))) (hS : MeasurableSet S)
    {p q : ℝ≥0∞} (hq : q < p * ((γ).prod γ) S)
    (hp : ∀ z ∈ S,
      let B := {a : Fin n → ℝ | dot a z.1 ≤ t ∧
        t < dot a (fun i => Real.cos θ * z.1 i + Real.sin θ * z.2 i)}
      let G := {a : Fin n → ℝ | dot a z.1 ≤ t ∧
        dot a (fun i => Real.cos θ * z.1 i + Real.sin θ * z.2 i) ≤ t}
      p ≤ (m : ℝ≥0∞) * γ B * (γ G) ^ (m - 1)) :
    ∃ A : Set (Fin n → ℝ), IsClosed A ∧ Convex ℝ A ∧
      ENNReal.ofReal (Real.sqrt (Real.pi / 2) * q.toReal / θ) ≤ gaussianSurfaceArea A := by
  let μ : Measure (Fin m → Fin n → ℝ) := Measure.pi fun _ => (γ : Measure (Fin n → ℝ))
  let E₁ : Set ((Fin m → Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) :=
    {w | ∀ j, dot (w.1 j) w.2.1 ≤ t}
  let E₂ : Set ((Fin m → Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) :=
    {w | ∀ j, dot (w.1 j) (fun i => Real.cos θ * w.2.1 i + Real.sin θ * w.2.2 i) ≤ t}
  have hE₁ : MeasurableSet E₁ := by
    rw [show E₁ = ⋂ j : Fin m, {w : (Fin m → Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) |
        dot (w.1 j) w.2.1 ≤ t} by
      ext; simp only [E₁, Set.mem_setOf_eq, Set.mem_iInter]]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const
  have hE₂ : MeasurableSet E₂ := by
    rw [show E₂ = ⋂ j : Fin m, {w : (Fin m → Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) |
        dot (w.1 j) (fun i => Real.cos θ * w.2.1 i + Real.sin θ * w.2.2 i) ≤ t} by
      ext; simp only [E₂, Set.mem_setOf_eq, Set.mem_iInter]]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const
  obtain ⟨a, ha⟩ := exists_large_section μ ((γ).prod γ) (hE₁.diff hE₂) hS hq (by
    intro z hz
    let B := {a : Fin n → ℝ | dot a z.1 ≤ t ∧
        t < dot a (fun i => Real.cos θ * z.1 i + Real.sin θ * z.2 i)}
    let G := {a : Fin n → ℝ | dot a z.1 ≤ t ∧
        dot a (fun i => Real.cos θ * z.1 i + Real.sin θ * z.2 i) ≤ t}
    have h₁ : MeasurableSet {a : Fin n → ℝ | dot a z.1 ≤ t} :=
      measurableSet_le (by fun_prop) measurable_const
    have h₂ : Measurable (fun a : Fin n → ℝ =>
        dot a (fun i => Real.cos θ * z.1 i + Real.sin θ * z.2 i)) := by fun_prop
    have hB : MeasurableSet B := h₁.inter (measurableSet_lt measurable_const h₂)
    have hG : MeasurableSet G := h₁.inter (measurableSet_le h₂ measurable_const)
    have hGB : Disjoint G B := Set.disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 hy.2
    refine (hp z hz).trans ?_
    rw [← measure_pi_one_exception γ hG hB hGB]
    apply measure_mono
    rintro a ⟨j, hj, ho⟩
    refine ⟨?_, fun hab => not_lt_of_ge (hab j) hj.2⟩
    intro k
    by_cases hk : k = j
    · subst k
      exact hj.1
    · exact (ho k hk).1)
  let A : Set (Fin n → ℝ) := {x | ∀ j, dot (a j) x ≤ t}
  obtain ⟨hclosed, hconvex⟩ := closed_convex_halfspace_intersection a t
  refine ⟨A, hclosed, hconvex, ?_⟩
  apply le_trans _ (rotationSensitivity_le_surfaceArea hclosed.measurableSet θ hθ)
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ hθ.le
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [rotationSensitivity_eq]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (ha.trans (measure_mono (by
    intro z hz
    exact fun h => hz.2 (h.mp hz.1))))

local notation "Q" => (fun x => ∑ i, x i ^ 2)

/-- With rare exceptional probability at least `cδ` and total failure at most
`Kδ`, a suitable common trial count produces a constant probability of the
one-exception event.

**Proof sketch.** Use the ceiling of `1/(4Kδ)`. The sum of the exceptional
probabilities is bounded below, and Bernoulli's inequality shows that all
other trials succeed with probability at least one half. -/
private lemma rare_trial_count {δ c K : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hK : 0 < K) (hsmall : K * δ ≤ 1) :
    ∃ m : ℕ, ∀ {p q : ℝ≥0∞}, p ≤ 1 → q ≤ 1 →
      ENNReal.ofReal (c * δ) ≤ p → 1 - ENNReal.ofReal (K * δ) ≤ q →
      ENNReal.ofReal (c / (8 * K)) ≤ (m : ℝ≥0∞) * p * q ^ (m - 1) := by
  let α := K * δ
  have hα : 0 < α := mul_pos hK hδ
  have hden : 0 < 4 * α := mul_pos (by norm_num) hα
  let m := ⌈1 / (4 * α)⌉₊
  have hmlow : 1 / (4 * α) ≤ (m : ℝ) := Nat.le_ceil _
  have hmpos : 1 ≤ m := Nat.one_le_ceil_iff.mpr (div_pos zero_lt_one hden)
  have hmhigh : (m : ℝ) < 1 / (4 * α) + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨m, fun {p q} hp₁ hq₁ hp hq => ?_⟩
  have hpreal : c * δ ≤ p.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hp₁)).mp hp
  have hqreal : 1 - α ≤ q.toReal := by
    have htmp := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hq₁) hq
    have hα₁ : ENNReal.ofReal (K * δ) ≤ 1 := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hsmall
    rw [ENNReal.toReal_sub_of_le hα₁ ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_ofReal hα.le] at htmp
    exact htmp
  have hmhigh' : ((m - 1 : ℕ) : ℝ) * α ≤ 1 / 4 := by
    rw [Nat.cast_sub hmpos, Nat.cast_one]
    have h := (lt_div_iff₀ hden).mp (show (m : ℝ) - 1 < 1 / (4 * α) by linarith)
    nlinarith
  have hbern := one_add_mul_le_pow (a := -α) (by linarith : (-2 : ℝ) ≤ -α) (m - 1)
  have hqpow : (1 / 2 : ℝ) ≤ q.toReal ^ (m - 1) := by
    calc
      _ ≤ 1 + ((m - 1 : ℕ) : ℝ) * -α := by linarith
      _ ≤ (1 - α) ^ (m - 1) := by simpa only [sub_eq_add_neg] using hbern
      _ ≤ _ := pow_le_pow_left₀ (sub_nonneg.mpr hsmall) hqreal _
  have hmprod : 1 / (4 * K) ≤ (m : ℝ) * δ := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * K)).mpr
    have h := (div_le_iff₀ hden).mp hmlow
    simpa only [α, mul_assoc, mul_comm δ, mul_left_comm] using h
  have hfinite : (m : ℝ≥0∞) * p * q ^ (m - 1) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) (ne_top_of_le_ne_top ENNReal.one_ne_top hp₁))
      (ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hq₁))
  apply (ENNReal.ofReal_le_iff_le_toReal hfinite).mpr
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow]
  calc
    _ = c * (1 / (4 * K)) * (1 / 2) := by ring
    _ ≤ c * ((m : ℝ) * δ) * q.toReal ^ (m - 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmprod hc.le) hqpow
        (by norm_num) (by positivity)
    _ = (m : ℝ) * (c * δ) * q.toReal ^ (m - 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpreal (by positivity))
      (by positivity)

private abbrev GaussianPair (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

private noncomputable def rotatedEndpoint {n : ℕ} (θ : ℝ) (z : GaussianPair n) : Fin n → ℝ :=
  fun i => Real.cos θ * z.1 i + Real.sin θ * z.2 i

private noncomputable def diagonalEndpoint {n : ℕ} (z : GaussianPair n) : Fin n → ℝ :=
  fun i => Real.sqrt (1 / 2) * z.1 i + Real.sqrt (1 / 2) * z.2 i

private def gaussianNormWindow (n : ℕ) : Set (Fin n → ℝ) :=
  {x | |Q x - (n : ℝ)| < 8 * Real.sqrt (n : ℝ)}

private def gaussianPairWindow (n : ℕ) (θ : ℝ) : Set (GaussianPair n) :=
  let S := gaussianNormWindow n
  (Prod.fst ⁻¹' S ∩ Prod.snd ⁻¹' S) ∩
    (diagonalEndpoint ⁻¹' S ∩ rotatedEndpoint θ ⁻¹' S)

/-- A pair of Gaussian inputs simultaneously has typical squared norm in both
coordinates, their normalized sum, and the rotated endpoint with constant probability.

**Proof sketch.** All four vectors have the standard law. Chebyshev's inequality
bounds each exceptional probability by (1/32), and a union bound suffices. -/
private lemma gaussianPairWindow_large {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    MeasurableSet (gaussianPairWindow n θ) ∧
      ENNReal.ofReal (1 / 2) ≤ ((γ).prod γ) (gaussianPairWindow n θ) := by
  let S := gaussianNormWindow n
  have hS : MeasurableSet S := measurableSet_lt (by
    show Measurable (fun x : Fin n → ℝ => |Q x - (n : ℝ)|)
    fun_prop) measurable_const
  have hSbig : (γ : Measure (Fin n → ℝ)) Sᶜ ≤ ENNReal.ofReal (1 / 32) := by
    have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hc : 0 < 8 * Real.sqrt (n : ℝ) := by positivity
    have h := meas_ge_le_variance_div_sq (memLp_sum_sq_gaussianPi (n := n)) hc
    rw [integral_sum_sq_gaussianPi, variance_sum_sq_gaussianPi] at h
    have heq : (2 * (n : ℝ)) / (8 * Real.sqrt (n : ℝ)) ^ 2 = 1 / 32 := by
      rw [mul_pow, Real.sq_sqrt hpos.le]
      field_simp
      norm_num
    rw [heq] at h
    simpa only [S, gaussianNormWindow, Set.compl_setOf, not_lt] using h
  have hD : MeasurePreserving (diagonalEndpoint (n := n)) ((γ).prod γ) γ := by
    apply measurePreserving_gaussianCombination _ _ (Real.sqrt_nonneg _)
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ ENNReal.ofReal (1 / 2))]
  have hR : MeasurePreserving (rotatedEndpoint θ (n := n)) ((γ).prod γ) γ := by
    simpa only [rotatedEndpoint, Function.comp_def, ContinuousLinearMap.rotation_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (measurePreserving_fst.comp (measurePreserving_gaussianRotation (n := n) θ))
  have hF : MeasurePreserving (@Prod.fst (Fin n → ℝ) (Fin n → ℝ)) ((γ).prod γ) γ :=
    measurePreserving_fst
  have hT : MeasurePreserving (@Prod.snd (Fin n → ℝ) (Fin n → ℝ)) ((γ).prod γ) γ :=
    measurePreserving_snd
  refine ⟨((hS.preimage hF.measurable).inter (hS.preimage hT.measurable)).inter
    ((hS.preimage hD.measurable).inter (hS.preimage hR.measurable)), ?_⟩
  have hbad : ((γ).prod γ) (gaussianPairWindow n θ)ᶜ ≤ ENNReal.ofReal (1 / 2) := by
    have hpre {f : GaussianPair n → Fin n → ℝ}
        (hf : MeasurePreserving f ((γ).prod γ) γ) :
        ((γ).prod γ) (f ⁻¹' Sᶜ) ≤ ENNReal.ofReal (1 / 32) := by
      rw [hf.measure_preimage hS.compl.nullMeasurableSet]
      exact hSbig
    change ((γ).prod γ) ((Prod.fst ⁻¹' S ∩ Prod.snd ⁻¹' S) ∩
      (diagonalEndpoint ⁻¹' S ∩ rotatedEndpoint θ ⁻¹' S))ᶜ ≤ ENNReal.ofReal (1 / 2)
    rw [Set.compl_inter, Set.compl_inter, Set.compl_inter, ← Set.preimage_compl,
      ← Set.preimage_compl, ← Set.preimage_compl, ← Set.preimage_compl]
    calc
      _ ≤ (ENNReal.ofReal (1 / 32) + ENNReal.ofReal (1 / 32)) +
          (ENNReal.ofReal (1 / 32) + ENNReal.ofReal (1 / 32)) :=
        (measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add (hpre hF) (hpre hT)))
          ((measure_union_le _ _).trans (add_le_add (hpre hD) (hpre hR))))
      _ ≤ _ := by
        repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
  rw [measure_compl (show MeasurableSet (gaussianPairWindow n θ) from
    ((hS.preimage hF.measurable).inter (hS.preimage hT.measurable)).inter
      ((hS.preimage hD.measurable).inter (hS.preimage hR.measurable)))
    (measure_ne_top _ _), measure_univ] at hbad
  have h := tsub_le_tsub_left hbad (1 : ℝ≥0∞)
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
  convert h using 1; norm_num

/-- The normalized coefficient vectors of the typical endpoints have nearly
unit variance.

**Proof sketch.** Dividing the vector by the square root of its dimension
rescales its squared norm into a fixed neighborhood of one. At the fourth-root
scale the resulting squared-norm error is at most eight. -/
private lemma gaussianNormWindow_scale {n : ℕ} {r : ℝ} (hr : 256 ≤ r) (hnr : (n : ℝ) = r ^ 4)
    {x : Fin n → ℝ} (hx : x ∈ gaussianNormWindow n) :
    ∃ A, A ∈ Set.Icc (1 / 2 : ℝ) 2 ∧
      Q (fun i => x i / r ^ 2) = A ^ 2 ∧ |r ^ 2 * (A ^ 2 - 1)| ≤ 8 := by
  let v : Fin n → ℝ := fun i => x i / r ^ 2
  let A := Real.sqrt (Q v)
  have hR : 0 < r ^ 2 := by positivity
  have heq : Q v = Q x / r ^ 4 := by
    dsimp only [v]
    simp_rw [div_pow]
    rw [← Finset.sum_div]
    ring
  have hAeq : Q v = A ^ 2 := (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  have hbound : |r ^ 2 * (A ^ 2 - 1)| ≤ 8 := by
    change |Q x - (n : ℝ)| < 8 * Real.sqrt (n : ℝ) at hx
    rw [hnr, show Real.sqrt (r ^ 4) = r ^ 2 by
      rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg r)]] at hx
    rw [← hAeq, heq, show r ^ 2 * (Q x / r ^ 4 - 1) = (Q x - r ^ 4) / r ^ 2 by
      field_simp, abs_div, abs_of_pos hR]
    exact (div_le_iff₀ hR).mpr hx.le
  have hs : -8 / r ^ 2 ≤ A ^ 2 - 1 ∧ A ^ 2 - 1 ≤ 8 / r ^ 2 := by
    constructor
    · exact (div_le_iff₀ hR).mpr (by
        simpa only [mul_comm] using (abs_le.mp hbound).1)
    · exact (le_div_iff₀ hR).mpr (by simpa only [mul_comm] using (abs_le.mp hbound).2)
  have hsmall : 8 / r ^ 2 ≤ 1 / 2 := by
    apply (div_le_iff₀ hR).mpr
    nlinarith
  have hnonneg : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨A, ⟨?_, ?_⟩, hAeq, hbound⟩
  · refine (sq_le_sq₀ (by norm_num) hnonneg).mp ?_
    have hlow := hs.1
    rw [neg_div] at hlow
    linarith
  · exact (sq_le_sq₀ hnonneg (by norm_num)).mp (by linarith [hs.2])

/-- The squared norm of the normalized sum determines the inner product. -/
private lemma diagonalEndpoint_sq {n : ℕ} (z : GaussianPair n) :
    Q (diagonalEndpoint z) = (Q z.1 + Q z.2) / 2 + dot z.1 z.2 := by
  have hc := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
  dsimp only [diagonalEndpoint]
  rw [add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  nlinarith [congrArg (fun x : ℝ => x * (z.1 i + z.2 i) ^ 2) hc]

/-- On the typical endpoint event the normalized normals have a probability of
one-sided crossing bounded below and a total rejection probability bounded
above, both on the Gaussian tail scale.

**Proof sketch.** Rescale the endpoint vectors by the square root of the
dimension. Their normalized sum controls the covariance. The projection
estimates bound crossing below and rejection above, and rescaling translates
the normalized scores back to the original halfspace threshold. -/
private lemma gaussianPairWindow_trials {n : ℕ} {r : ℝ} (hr : 256 ≤ r)
    (hnr : (n : ℝ) = r ^ 4) {z : GaussianPair n}
    (hz : z ∈ gaussianPairWindow n (Real.arcsin r⁻¹)) :
    let θ := Real.arcsin r⁻¹
    let t := r ^ 3
    let B := {a : Fin n → ℝ | dot a z.1 ≤ t ∧ t < dot a (rotatedEndpoint θ z)}
    let G := {a : Fin n → ℝ | dot a z.1 ≤ t ∧ dot a (rotatedEndpoint θ z) ≤ t}
    ENNReal.ofReal (Real.exp (-16) * standardGaussianPDF 33 * (standardGaussianPDF r / r)) ≤ γ B ∧
      1 - ENNReal.ofReal (4 * Real.exp 16 * (standardGaussianPDF r / r)) ≤ γ G := by
  let θ := Real.arcsin r⁻¹
  let x := z.1
  let y := z.2
  let w := rotatedEndpoint θ z
  let x' : Fin n → ℝ := fun i => x i / r ^ 2
  let y' : Fin n → ℝ := fun i => y i / r ^ 2
  let w' : Fin n → ℝ := fun i => w i / r ^ 2
  have hR : 0 < r ^ 2 := by positivity
  obtain ⟨⟨hx, hy⟩, ⟨hD, hw⟩⟩ := hz
  obtain ⟨A, hA, hAx, hAvar⟩ := gaussianNormWindow_scale hr hnr hx
  obtain ⟨B, hB, hBy, _⟩ := gaussianNormWindow_scale hr hnr hy
  obtain ⟨C, hC, hCw, hCvar⟩ := gaussianNormWindow_scale hr hnr hw
  let ρ := dot x' y' / (A * B)
  have hAB : 1 / 4 ≤ A * B := by
    have := mul_le_mul hA.1 hB.1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith [hA.1])
    linarith
  have hABpos : 0 < A * B := by linarith
  have hρeq : dot x' y' = ρ * (A * B) := (div_mul_cancel₀ _ hABpos.ne').symm
  have hxy : |dot x y| ≤ 16 * r ^ 2 := by
    have hsqrt : Real.sqrt (n : ℝ) = r ^ 2 := by
      rw [hnr, show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg r)]
    have h₁ := abs_lt.mp (show |Q x - (n : ℝ)| < 8 * Real.sqrt (n : ℝ) from hx)
    have h₂ := abs_lt.mp (show |Q y - (n : ℝ)| < 8 * Real.sqrt (n : ℝ) from hy)
    have h₃ := abs_lt.mp (show |Q (diagonalEndpoint z) - (n : ℝ)| <
      8 * Real.sqrt (n : ℝ) from hD)
    rw [diagonalEndpoint_sq, hsqrt] at h₃
    rw [hsqrt] at h₁ h₂
    exact abs_le.mpr ⟨by linarith [h₁.2, h₂.2, h₃.1], by linarith [h₁.1, h₂.1, h₃.2]⟩
  have hρ : |ρ| ≤ 64 / r ^ 2 := by
    have heq : dot x' y' = dot x y / r ^ 4 := by
      dsimp only [x', y']
      simp_rw [div_mul_div_comm, ← pow_add]
      rw [← Finset.sum_div]
    change |dot x' y' / (A * B)| ≤ _
    rw [heq, abs_div, abs_div, abs_of_pos (by positivity : 0 < r ^ 4), abs_of_pos hABpos]
    apply (div_le_iff₀ hABpos).mpr
    apply (div_le_iff₀ (by positivity : 0 < r ^ 4)).mpr
    refine hxy.trans ?_
    rw [show 64 / r ^ 2 * (A * B) * r ^ 4 = (64 * r ^ 2) * (A * B) by field_simp]
    have := mul_le_mul_of_nonneg_left hAB (by positivity : 0 ≤ 64 * r ^ 2)
    linarith
  have hrot : w' = fun i => Real.cos θ * x' i + Real.sin θ * y' i := by
    ext i
    dsimp [w', w, rotatedEndpoint, x', y', x, y]
    ring
  have hscale (a v : Fin n → ℝ) : dot a (fun i => v i / r ^ 2) = dot a v / r ^ 2 := by
    change (∑ i, a i * (v i / r ^ 2)) = (∑ i, a i * v i) / r ^ 2
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
  have hRr : r * r ^ 2 = r ^ 3 := by ring
  have hle (a v : Fin n → ℝ) :
      dot a (fun i => v i / r ^ 2) ≤ r ↔ dot a v ≤ r ^ 3 := by
    rw [hscale, div_le_iff₀ hR, hRr]
  have hlt (a v : Fin n → ℝ) :
      r < dot a (fun i => v i / r ^ 2) ↔ r ^ 3 < dot a v := by
    rw [hscale, lt_div_iff₀ hR, hRr]
  constructor
  · have h := gaussian_projection_cross_ge x' y' hr hA hB hAx hBy hρeq hAvar hρ
    change _ ≤ (γ : Measure (Fin n → ℝ)) {a | dot a x' ≤ r ∧ r < dot a
      (fun i => Real.cos θ * x' i + Real.sin θ * y' i)} at h
    rw [← hrot] at h
    simpa only [x', w', hle, hlt] using h
  · have h := gaussian_projection_both_ge x' w' (by linarith : 0 < r)
      hA hC hAx hCw hAvar hCvar
    simpa only [x', w', hle] using h

/-- A rotation whose sine is `1/r` has angle at most `π/(2r)`. -/
private lemma arcsin_inv_le {r : ℝ} (hr : 1 ≤ r) :
    Real.arcsin r⁻¹ ≤ (Real.pi / 2) / r := by
  have hrpos : 0 < r := by linarith
  have hir : 0 < r⁻¹ := inv_pos.mpr hrpos
  have hir' : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hθ : 0 ≤ Real.arcsin r⁻¹ := Real.arcsin_nonneg.mpr hir.le
  have h := Real.mul_le_sin hθ (Real.arcsin_le_pi_div_two _)
  rw [Real.sin_arcsin (by linarith) hir',
    show 2 / Real.pi * Real.arcsin r⁻¹ = Real.arcsin r⁻¹ / (Real.pi / 2) by
      field_simp] at h
  simpa only [div_eq_mul_inv, mul_comm] using
    (div_le_iff₀ (by positivity : 0 < Real.pi / 2)).mp h

/-- The probabilistic construction gives a convex set with large area in all
dimensions in which the fourth-root scale is sufficiently large.

**Proof sketch.** For typical endpoints, the scalar projection rectangle gives
one-sided crossing probability proportional to the Gaussian tail scale.
The union bound gives a comparable total rejection bound. Sample a number of
independent normals inversely proportional to that scale and average the
one-exception event. Since the rotation angle is of order the reciprocal
fourth-root scale, a fixed positive disagreement probability yields the bound. -/
private lemma exists_large_convex_area {n : ℕ} (hn : 0 < n) {r : ℝ}
    (hr : 256 ≤ r) (hnr : (n : ℝ) = r ^ 4)
    (hsmall : (4 * Real.exp 16) * standardGaussianPDF 0 ≤ r) :
    ∃ A : Set (Fin n → ℝ), IsClosed A ∧ Convex ℝ A ∧
      ENNReal.ofReal ((Real.sqrt (Real.pi / 2) *
        ((Real.exp (-16) * standardGaussianPDF 33) / (8 * (4 * Real.exp 16)) / 4) /
          (Real.pi / 2)) * r) ≤ gaussianSurfaceArea A := by
  let c := Real.exp (-16) * standardGaussianPDF 33
  let K := 4 * Real.exp 16
  let δ := standardGaussianPDF r / r
  let e := c / (8 * K)
  let θ := Real.arcsin r⁻¹
  have hrpos : 0 < r := by linarith
  have hc : 0 < c := mul_pos (Real.exp_pos _) (standardGaussianPDF_pos _)
  have hK : 0 < K := by dsimp only [K]; positivity
  have he : 0 < e := div_pos hc (by positivity)
  have hδ : 0 < δ := div_pos (standardGaussianPDF_pos _) hrpos
  have hs : K * δ ≤ 1 := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_le_one hrpos]
    exact (mul_le_mul_of_nonneg_left (standardGaussianPDF_le_at_zero r) hK.le).trans hsmall
  have hθ : 0 < θ := Real.arcsin_pos.mpr (inv_pos.mpr hrpos)
  obtain ⟨m, hm⟩ := rare_trial_count hδ hc hK hs
  obtain ⟨hM, hS⟩ := gaussianPairWindow_large hn θ
  have hq : ENNReal.ofReal (e / 4) < ENNReal.ofReal e * ((γ).prod γ) (gaussianPairWindow n θ) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_left' hS _)
    rw [← ENNReal.ofReal_mul he.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨A, hA, hAc, harea⟩ := exists_convex_surfaceArea_ge_of_trials (m := m)
    (r ^ 3) θ hθ (gaussianPairWindow n θ) hM hq (by
      intro z hz
      obtain ⟨hp', hq'⟩ := gaussianPairWindow_trials hr hnr hz
      exact hm prob_le_one prob_le_one hp' hq')
  refine ⟨A, hA, hAc, le_trans ?_ harea⟩
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ e / 4)]
  apply ENNReal.ofReal_le_ofReal
  change Real.sqrt (Real.pi / 2) * (e / 4) / (Real.pi / 2) * r ≤
    Real.sqrt (Real.pi / 2) * (e / 4) / θ
  rw [div_mul_eq_mul_div, ← div_div_eq_mul_div]
  apply div_le_div_of_nonneg_left (by positivity) hθ
  exact arcsin_inv_le (by linarith)

/-- The one-quarter dimension exponent for convex Gaussian surface area is
sharp up to a universal constant. [Naz03, main theorem, lower bound]

The proof uses Gaussian normals and the rotation definition of surface area.

**Proof sketch.** At large dimensions, take independent Gaussian halfspace
normals with threshold equal to the three-quarter power of the dimension.
Conditioned on typical Gaussian rotation endpoints, one normal crosses the
threshold with probability of order the Gaussian tail at the fourth-root
scale. Choose sufficiently many independent trials and use an averaging
argument to get a closed convex set with constant disagreement probability
at angle of order the reciprocal fourth-root scale. Cover the finitely many
smaller dimensions with a coordinate halfspace. -/
theorem exists_convex_surfaceArea_ge_random :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∃ A : Set (Fin n → ℝ),
      IsClosed A ∧ Convex ℝ A ∧
        ENNReal.ofReal (c * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ gaussianSurfaceArea A := by
  let R := max (256 : ℝ) ((4 * Real.exp 16) * standardGaussianPDF 0)
  let c₁ := Real.sqrt (Real.pi / 2) *
    ((Real.exp (-16) * standardGaussianPDF 33) / (8 * (4 * Real.exp 16)) / 4) /
      (Real.pi / 2)
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc₁ : 0 < c₁ := by
    dsimp only [c₁]
    have := standardGaussianPDF_pos 33
    positivity
  let c := min c₁ (standardGaussianPDF 0 / R)
  refine ⟨c, lt_min hc₁ (div_pos (standardGaussianPDF_pos _) hR), ?_⟩
  intro n hn
  let r := Real.sqrt (Real.sqrt (n : ℝ))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hpow : (n : ℝ) ^ (1 / 4 : ℝ) = r := by
    rw [show r = Real.sqrt (Real.sqrt (n : ℝ)) by rfl, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hnr : (n : ℝ) = r ^ 4 := by
    calc
      _ = (Real.sqrt (n : ℝ)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ = (r ^ 2) ^ 2 := by rw [show r ^ 2 = Real.sqrt (n : ℝ) from Real.sq_sqrt (by positivity)]
      _ = _ := by ring
  rw [hpow]
  by_cases hbig : R ≤ r
  · obtain ⟨A, hA, hAc, harea⟩ := exists_large_convex_area hn
      ((le_max_left _ _).trans hbig) hnr ((le_max_right _ _).trans hbig)
    exact ⟨A, hA, hAc, (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hr)).trans harea⟩
  · let a : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
    let A : Set (Fin n → ℝ) := {x | dot a x ≤ 0}
    have ha : (∑ i, a i ^ 2) = 1 := by
      simp [a, Pi.single_apply, ite_pow]
    have hAc : IsClosed A ∧ Convex ℝ A := by
      simpa only [A, Fin.forall_fin_one] using
        closed_convex_halfspace_intersection (m := 1) (fun _ => a) 0
    refine ⟨A, hAc.1, hAc.2, ?_⟩
    rw [surfaceArea_halfspace a ha 0]
    apply ENNReal.ofReal_le_ofReal
    calc
      c * r ≤ (standardGaussianPDF 0 / R) * r :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hr
      _ ≤ (standardGaussianPDF 0 / R) * R :=
        mul_le_mul_of_nonneg_left (le_of_not_ge hbig)
          (div_nonneg (standardGaussianPDF_pos _).le hR.le)
      _ = _ := div_mul_cancel₀ _ hR.ne'

end BooleanAnalysis.GaussianSpace
