/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceRelaxation.MaskedCrossing
import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceRelaxation.MaskedTube
import TCSlib.BooleanAnalysis.GaussianSpace.SurfaceArea

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Gaussian Minkowski content of finite convex unions

## Main definitions

Private component masks assign boundary-tube points and rotation crossings.

## Main results

The normalized frontier-tube limit agrees with rotation perimeter.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014. May 2021 arXiv edition, §11.4, equations (11.13)–(11.14).
-/

open Set MeasureTheory Metric Filter
open scoped ENNReal

namespace BooleanAnalysis.GaussianSpace.ConvexSurface

/-- The frontier of a finite union of pairwise disjoint closed sets consists
exactly of the component frontiers.

**Proof sketch.** At any component, separate that closed set from the closed
union of all the others. Their interiors distribute over the union. The
frontier identity then follows by subtracting interiors from closed sets. -/
private lemma frontier_iUnion_of_pairwise_disjoint {ι X : Type*} [Finite ι] [TopologicalSpace X]
    (C : ι → Set X) (hclosed : ∀ i, IsClosed (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) :
    frontier (⋃ i, C i) = ⋃ i, frontier (C i) := by
  classical
  have hC : IsClosed (⋃ i, C i) := isClosed_iUnion_of_finite hclosed
  have hu (i : ι) : (⋃ j, C j) = C i ∪ ⋃ j : {j // j ≠ i}, C j := by
    ext x
    simp only [mem_iUnion, mem_union, Subtype.exists]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr ⟨j, hji, hj⟩
    · rintro (hi | ⟨j, _, hj⟩)
      · exact ⟨i, hi⟩
      · exact ⟨j, hj⟩
  have hsep (i : ι) : Disjoint (C i) (⋃ j : {j // j ≠ i}, C j) := by
    rw [disjoint_iUnion_right]
    intro j
    exact hd (Ne.symm j.2)
  ext x
  rw [hC.frontier_eq]
  simp only [mem_diff, mem_iUnion, fun i => (hclosed i).frontier_eq]
  constructor
  · rintro ⟨⟨i, hi⟩, hn⟩
    exact ⟨i, hi, fun hint => hn (interior_mono (subset_iUnion C i) hint)⟩
  · rintro ⟨i, hi, hn⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [hu i, interior_union_of_disjoint_closure]
    · rintro (hint | hint)
      · exact hn hint
      · exact (Set.disjoint_left.mp (hsep i)) hi (interior_subset hint)
    · have hrest : IsClosed (⋃ j : {j // j ≠ i}, C j) :=
        isClosed_iUnion_of_finite fun j => hclosed j
      simpa only [(hclosed i).closure_eq, hrest.closure_eq] using hsep i

/-- A finite union has a closed tube equal to the union of the component tubes. -/
private lemma cthickening_iUnion_finite {ι X : Type*} [Finite ι] [PseudoEMetricSpace X]
    (C : ι → Set X) (r : ℝ) : cthickening r (⋃ i, C i) = ⋃ i, cthickening r (C i) := by
  classical
  ext x
  simp only [cthickening, Set.mem_setOf_eq, EMetric.infEdist_iUnion, mem_iUnion]
  cases isEmpty_or_nonempty ι with
  | inl he => simp [iInf_of_empty]
  | inr hn =>
    letI : Fintype ι := Fintype.ofFinite ι
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun i => EMetric.infEdist x (C i))
      Finset.univ_nonempty
    constructor
    · intro h
      exact ⟨i, (le_iInf fun j => hi j (Finset.mem_univ j)).trans h⟩
    · rintro ⟨i, hi⟩
      exact (iInf_le _ i).trans hi

/-- Resolve overlaps in a family of sets by assigning each point to the least
index of a set that contains it. -/
private def ownedPart {ι X : Type*} [LT ι] (B : ι → Set X) (i : ι) : Set X :=
  B i \ ⋃ j : {j // j < i}, B j

private lemma iUnion_ownedPart {ι X : Type*} [Fintype ι] [LinearOrder ι] (B : ι → Set X) :
    (⋃ i, ownedPart B i) = ⋃ i, B i := by
  classical
  ext x
  simp only [mem_iUnion, ownedPart, mem_diff]
  constructor
  · rintro ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    let s := Finset.univ.filter (fun j => x ∈ B j)
    have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    refine ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2, ?_⟩
    rintro ⟨⟨j, hj⟩, hx⟩
    exact hj.not_ge (s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))

private lemma pairwiseDisjoint_ownedPart {ι X : Type*} [LinearOrder ι] (B : ι → Set X) :
    Pairwise (Function.onFun Disjoint (ownedPart B)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj.2 (mem_iUnion.mpr ⟨⟨i, h⟩, hi.1⟩)
  · exact hi.2 (mem_iUnion.mpr ⟨⟨j, h⟩, hj.1⟩)

private lemma measurableSet_ownedPart {ι X : Type*} [Finite ι] [LT ι] [MeasurableSpace X]
    {B : ι → Set X} (hB : ∀ i, MeasurableSet (B i)) (i : ι) :
    MeasurableSet (ownedPart B i) := (hB i).diff (MeasurableSet.iUnion fun j => hB j)

/-- A crossing of a disjoint union belongs to the component containing its
inside endpoint. -/
private def ownedCrossing {ι X Y : Type*} (C : ι → Set X) (i : ι) (a b : Y → X) : Set Y :=
  {z | (a z ∈ C i ∧ b z ∉ ⋃ j, C j) ∨ (b z ∈ C i ∧ a z ∉ ⋃ j, C j)}

private lemma iUnion_ownedCrossing {ι X Y : Type*} (C : ι → Set X) (a b : Y → X) :
    (⋃ i, ownedCrossing C i a b) = {z | ¬ (a z ∈ ⋃ i, C i ↔ b z ∈ ⋃ i, C i)} := by
  classical
  ext z
  simp only [mem_iUnion, ownedCrossing, mem_setOf_eq]
  constructor
  · rintro ⟨i, (⟨ha, hb⟩ | ⟨hb, ha⟩)⟩
    · exact fun h => hb (h.mp ⟨i, ha⟩)
    · exact fun h => ha (h.mpr ⟨i, hb⟩)
  · intro hz
    by_cases ha : ∃ i, a z ∈ C i
    · obtain ⟨i, hi⟩ := ha
      exact ⟨i, Or.inl ⟨hi, fun hb => hz ⟨fun _ => hb, fun _ => ⟨i, hi⟩⟩⟩⟩
    · obtain ⟨i, hi⟩ : ∃ i, b z ∈ C i := by
        by_contra hb
        exact hz ⟨fun h => (ha h).elim, fun h => (hb h).elim⟩
      exact ⟨i, Or.inr ⟨hi, ha⟩⟩

private lemma pairwiseDisjoint_ownedCrossing {ι X Y : Type*} {C : ι → Set X}
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) (a b : Y → X) :
    Pairwise (Function.onFun Disjoint (fun i => ownedCrossing C i a b)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact Set.disjoint_left.mp (hd hij) hi.1 hj.1
  · exact hi.2 (mem_iUnion.mpr ⟨j, hj.1⟩)
  · exact hi.2 (mem_iUnion.mpr ⟨j, hj.1⟩)
  · exact Set.disjoint_left.mp (hd hij) hi.1 hj.1

private lemma measurableSet_ownedCrossing {ι X Y : Type*} [Countable ι]
    [MeasurableSpace X] [MeasurableSpace Y] {C : ι → Set X} (hC : ∀ i, MeasurableSet (C i))
    {a b : Y → X} (ha : Measurable a) (hb : Measurable b) (i : ι) :
    MeasurableSet (ownedCrossing C i a b) :=
  (((hC i).preimage ha).inter ((MeasurableSet.iUnion hC).preimage hb).compl).union
    (((hC i).preimage hb).inter ((MeasurableSet.iUnion hC).preimage ha).compl)

private lemma ownedCrossing_subset_crossing {ι X Y : Type*} (C : ι → Set X) (i : ι) (a b : Y → X) :
    ownedCrossing C i a b ⊆ {z | ¬ (a z ∈ C i ↔ b z ∈ C i)} := by
  intro z hz h
  rcases hz with hz | hz
  · exact hz.2 (mem_iUnion.mpr ⟨i, h.mp hz.1⟩)
  · exact hz.2 (mem_iUnion.mpr ⟨i, h.mpr hz.1⟩)

end BooleanAnalysis.GaussianSpace.ConvexSurface

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace BooleanAnalysis.GaussianSpace.ConvexSurface


local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
local notation "V" n:arg => Fin n → ℝ
local notation "S" n:arg => sphere (0 : E n) 1

/-- A neighborhood of a point of one component excludes every other
component of a finite family of disjoint closed sets. -/
private lemma exists_nhds_avoiding_components {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {C : ι → Set X} (hclosed : ∀ i, IsClosed (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) {i : ι} {x : X} (hx : x ∈ C i) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ j, j ≠ i → y ∉ C j := by
  let B := ⋃ j : {j // j ≠ i}, C j
  have hB : IsClosed B := isClosed_iUnion_of_finite fun j => hclosed j
  have hxB : x ∉ B := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (hd (Ne.symm j.2)) hx hj
  exact ⟨Bᶜ, hB.isOpen_compl.mem_nhds hxB, fun y hy j hj hyj =>
    hy (mem_iUnion.mpr ⟨⟨j, hj⟩, hyj⟩)⟩

/-- Small tubes around other component frontiers miss a fixed neighborhood
of any point on a given frontier.

**Proof sketch.** Start with a ball missing the other frontiers. A point
in the concentric half-ball cannot be less than half the original
radius from one of those frontiers, by the triangle inequality. -/
private lemma exists_nhds_avoiding_other_tubes {ι X : Type*} [Finite ι] [MetricSpace X]
    {C : ι → Set X} (hclosed : ∀ i, IsClosed (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) {i : ι} {x : X}
    (hx : x ∈ frontier (C i)) :
    ∃ U ∈ 𝓝 x, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ U, ∀ j, j ≠ i →
      y ∉ cthickening (t / 2) (frontier (C j)) := by
  have hF (i : ι) : frontier (C i) ⊆ C i := fun _ hy =>
    (hclosed i).closure_eq ▸ frontier_subset_closure hy
  have hdF : Pairwise (fun i j => Disjoint (frontier (C i)) (frontier (C j))) :=
    fun i j hij => (hd hij).mono (hF i) (hF j)
  obtain ⟨U, hU, havoids⟩ := exists_nhds_avoiding_components
    (C := fun j => frontier (C j)) (fun _ => isClosed_frontier) hdF hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ball x (ε / 2), ball_mem_nhds x (half_pos hε), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht y hy j hj hyt
  have hyt' := cthickening_subset_thickening' (half_pos hε) (div_lt_div_of_pos_right ht.2 two_pos)
    (frontier (C j)) hyt
  obtain ⟨z, hz, hdist⟩ := mem_thickening_iff.mp hyt'
  apply havoids z _ j hj hz
  apply hball
  rw [mem_ball] at hy ⊢
  exact (dist_triangle z y x).trans_lt (by rw [dist_comm z y]; linarith)

private lemma ownedCrossing_iff_of_no_other {ι X Y : Type*} {C : ι → Set X}
    (i : ι) (a b : Y → X) (z : Y)
    (ha : ∀ j, j ≠ i → a z ∉ C j) (hb : ∀ j, j ≠ i → b z ∉ C j) :
    z ∈ ownedCrossing C i a b ↔ ¬ (a z ∈ C i ↔ b z ∈ C i) := by
  have h (x : X) (hx : ∀ j, j ≠ i → x ∉ C j) : x ∈ (⋃ j, C j) ↔ x ∈ C i := by
    constructor
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      by_cases hj' : j = i
      · exact hj' ▸ hj
      · exact (hx j hj' hj).elim
    · exact fun h => mem_iUnion.mpr ⟨i, h⟩
  change ((a z ∈ C i ∧ b z ∉ ⋃ j, C j) ∨
    (b z ∈ C i ∧ a z ∉ ⋃ j, C j)) ↔ _
  rw [h (a z) ha, h (b z) hb]
  tauto

/-- The rotated Euclidean endpoint written in the same coordinates as the
original endpoint. -/
private noncomputable def surfaceRotatedEndpoint {n : ℕ} (t : ℝ) (z : E n × V n) : E n :=
  Real.cos t • z.1 + Real.sin t • (WithLp.toLp 2 z.2 : E n)

private lemma surfaceRotatedEndpoint_continuous {n : ℕ} (t : ℝ) :
    Continuous (surfaceRotatedEndpoint (n := n) t) := by
  unfold surfaceRotatedEndpoint
  fun_prop

/-- Along a fixed ray, a crossing of a component is eventually also a
crossing of the union.

**Proof sketch.** If the ray has a finite boundary radius, both endpoints
approach the corresponding boundary point uniformly over the localized
crossing section. That point has a neighborhood avoiding all other
components. A ray of gauge zero has an eventually empty crossing section. -/
private lemma eventually_ownedCrossing_onRay {n m : ℕ} {C : Fin m → Set (E n)}
    (hclosed : ∀ i, IsClosed (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) (i : Fin m)
    (c : E n) {K : Set (E n)} (hKcv : Convex ℝ K) (hK0 : K ∈ 𝓝 0)
    (hcent : K = (fun x : E n => c + x) ⁻¹' C i) {L : ℝ≥0}
    (hL : LipschitzWith L (gauge K)) (z : S n × V n) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ r > 0,
      r ∈ crossingSection (fun t => ownedCrossing C i Prod.fst (surfaceRotatedEndpoint t))
        c t z ↔ r ∈ onRayCrossing (gauge K) c t z := by
  let u : E n := z.1
  let y : E n := WithLp.toLp 2 z.2
  let p := gauge K
  have hhom (r : ℝ) (hr : 0 ≤ r) (x : E n) : p (r • x) = r * p x := by
    rw [show p = gauge K from rfl, gauge_smul_of_nonneg hr, smul_eq_mul]
  have hKcl : IsClosed K := hcent ▸ (hclosed i).preimage (by fun_prop)
  have hlevel (x : E n) : p x ≤ 1 ↔ c + x ∈ C i := by
    rw [show p = gauge K from rfl, gauge_le_one_iff_mem_closure hKcv hK0, hKcl.closure_eq, hcent]
    rfl
  have hagree (t r : ℝ) : r ∈ onRayCrossing p c t z ↔
      ¬ ((c + r • u, z.2).1 ∈ C i ↔ surfaceRotatedEndpoint t (c + r • u, z.2) ∈ C i) := by
    change (¬ (p (r • u) ≤ 1 ↔ p (surfaceRotatedEndpoint t (c + r • u, z.2) - c) ≤ 1)) ↔ _
    have hcancel (x : E n) : c + (x - c) = x := by abel
    simp only [hlevel, hcancel]
  have hsub (t r : ℝ) :
      r ∈ crossingSection (fun t => ownedCrossing C i Prod.fst (surfaceRotatedEndpoint t))
        c t z → r ∈ onRayCrossing p c t z :=
    fun hr => (hagree t r).mpr (ownedCrossing_subset_crossing _ _ _ _ hr.2)
  have ht₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    Filter.Eventually.mono (show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 1 from
      Ioo_mem_nhdsGT zero_lt_one) fun _ h => h.2
  have htcos : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 / 2 < Real.cos t :=
    (Real.continuous_cos.continuousAt.eventually_const_lt (by rw [Real.cos_zero]; norm_num))
      |>.filter_mono nhdsWithin_le_nhds
  let B := 1 + (L : ℝ) * (‖c‖ + ‖y‖)
  by_cases hpu : 0 < p u
  · let R := (p u)⁻¹
    have hR : 0 < R := inv_pos.mpr hpu
    have hRu : R * p u = 1 := inv_mul_cancel₀ hpu.ne'
    obtain ⟨O, hO, havoid⟩ := exists_nhds_avoiding_components hclosed hd
      ((hlevel _).mp (by rw [hhom _ hR.le, hRu]))
    let F : ℝ × ℝ → E n := fun q => c + q.2 • u
    let Q : ℝ × ℝ → E n := fun q =>
      Real.cos q.1 • (c + q.2 • u) + Real.sin q.1 • y
    have hF : Continuous F := by dsimp [F]; fun_prop
    have hQ : Continuous Q := by dsimp [Q]; fun_prop
    have hpreF : F ⁻¹' O ∈ 𝓝 ((0 : ℝ), R) := hF.continuousAt (by simpa [F] using hO)
    have hpreQ : Q ⁻¹' O ∈ 𝓝 ((0 : ℝ), R) := hQ.continuousAt (by simpa [Q] using hO)
    have hmem := inter_mem hpreF hpreQ
    rw [nhds_prod_eq] at hmem
    obtain ⟨U, hU, W, hW, hrect⟩ := Filter.mem_prod_iff.mp hmem
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * R * (t * B) < ε :=
      (ContinuousAt.eventually_lt (x₀ := (0 : ℝ)) (f := fun t : ℝ => 2 * R * (t * B))
        (g := fun _ => ε) (by fun_prop) continuousAt_const
        (by simpa using hε)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, ht₁, htcos, hsmall,
      nhdsWithin_le_nhds hU] with t ht ht1 ht2 hs htu
    intro r hr
    refine ⟨hsub t r, fun hc => ⟨hr, ?_⟩⟩
    have hloc := radial_crossing_localization hL hhom c u y hr.le hR hRu
      (mem_Ioi.mp ht).le ht1.le ht2.le hc
    have htr := hrect (mk_mem_prod htu (hball (by
      rw [mem_ball, Real.dist_eq]
      exact hloc.trans_lt hs)))
    exact (ownedCrossing_iff_of_no_other i Prod.fst (surfaceRotatedEndpoint t)
      (c + r • u, z.2) (havoid _ htr.1) (havoid _ htr.2)).mpr ((hagree t r).mp hc)
  · have hzero : p u = 0 := le_antisymm (le_of_not_gt hpu) (gauge_nonneg _)
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ((L : ℝ) * (‖c‖ + ‖y‖)) < 1 :=
      (ContinuousAt.eventually_lt (x₀ := (0 : ℝ))
        (f := fun t : ℝ => t * ((L : ℝ) * (‖c‖ + ‖y‖))) (g := fun _ => 1)
        (by fun_prop) continuousAt_const (by simp)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, ht₁, htcos, hsmall] with t ht ht1 ht2 hs
    intro r hr
    refine ⟨hsub t r, fun hc => (hc ?_).elim⟩
    exact no_radial_crossing_of_gauge_zero hL hhom c u y hr.le hzero (mem_Ioi.mp ht).le ht1.le
      (by linarith) hs.le

end BooleanAnalysis.GaussianSpace.ConvexSurface

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal BigOperators

namespace BooleanAnalysis.GaussianSpace.ConvexSurface

open ThresholdFunctions

local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
local notation "V" n:arg => Fin n → ℝ
local notation "S" n:arg => sphere (0 : E n) 1
local notation "γ" => Measure.pi (fun _ : Fin _ => standardGaussianMeasure)

private local instance finiteUnionGaussianProbability : IsProbabilityMeasure standardGaussianMeasure :=
  standardGaussianMeasure_eq ▸ inferInstance

private abbrev tubePart {n m : ℕ} (C : Fin m → Set (E n)) (i : Fin m) (t : ℝ) :=
  ownedPart (fun j => cthickening (t / 2) (frontier (C j))) i

private noncomputable abbrev crossingPart {n m : ℕ} (C : Fin m → Set (E n))
    (i : Fin m) (t : ℝ) :=
  ownedCrossing C i Prod.fst (surfaceRotatedEndpoint t)

private lemma measurableSet_tubePart {n m : ℕ} (C : Fin m → Set (E n))
    (i : Fin m) (t : ℝ) : MeasurableSet (tubePart C i t) :=
  measurableSet_ownedPart (fun _ => isClosed_cthickening.measurableSet) i

private lemma measurableSet_crossingPart {n m : ℕ} {C : Fin m → Set (E n)}
    (hc : ∀ i, IsClosed (C i)) (i : Fin m) (t : ℝ) : MeasurableSet (crossingPart C i t) :=
  measurableSet_ownedCrossing (fun i => (hc i).measurableSet) measurable_fst
    (surfaceRotatedEndpoint_continuous t).measurable i

/-- Translating a set to a chosen center transports its frontier tube exactly. -/
private lemma mem_centered_tube_iff {n : ℕ} (c x : E n) (D : Set (E n)) (t : ℝ) :
    x ∈ cthickening (t / 2) (frontier ((fun x => c + x) ⁻¹' D)) ↔
      c + x ∈ cthickening (t / 2) (frontier D) := by
  let e := Homeomorph.addLeft c
  have hF : e '' frontier ((fun x => c + x) ⁻¹' D) = frontier D := by
    change e '' frontier (e ⁻¹' D) = _
    rw [← e.preimage_frontier, e.image_preimage]
  change EMetric.infEdist x (frontier ((fun x => c + x) ⁻¹' D)) ≤ ENNReal.ofReal (t / 2) ↔
    EMetric.infEdist (e x) (frontier D) ≤ ENNReal.ofReal (t / 2)
  rw [← hF]
  change _ ↔ EMetric.infEdist (c + x) ((fun y => c + y) '' _) ≤ _
  rw [EMetric.infEdist_image (isometry_add_left c)]

/-- The angular limit of each component's owned frontier tube also gives the
component's owned rotation-crossing limit after Gaussian normalization.

**Proof sketch.** Center the component at an interior point. The other
components miss a neighborhood of each of its boundary points. This makes
the owned tube and crossing masks locally complete. Apply the two masked
polar limits. Their angular integrands coincide after the Gaussian
absolute-direction moment and the rotation normalization. -/
private lemma component_tube_crossing_limits {n m : ℕ} (hn : 0 < n)
    (C : Fin m → Set (E n)) (hc : ∀ j, IsClosed (C j))
    (hv : ∀ j, Convex ℝ (C j))
    (hi : ∀ j, (interior (C j)).Nonempty)
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) (i : Fin m) :
    ∃ P : ℝ≥0∞,
      Tendsto (fun t => γ {x : V n | WithLp.toLp 2 x ∈ tubePart C i t} / ENNReal.ofReal t)
        (𝓝[>] 0) (𝓝 P) ∧
      Tendsto (fun t => ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
        (((γ).prod γ) {z : V n × V n | (WithLp.toLp 2 z.1, z.2) ∈ crossingPart C i t} /
          ENNReal.ofReal t)) (𝓝[>] 0) (𝓝 P) := by
  obtain ⟨c, hci⟩ := hi i
  let K : Set (E n) := (fun x => c + x) ⁻¹' C i
  have hKv : Convex ℝ K := (hv i).translate_preimage_right c
  have hKn : K ∈ 𝓝 0 := by
    have h : ContinuousAt (fun z : E n => c + z) 0 := by fun_prop
    exact h (by simpa using mem_interior_iff_mem_nhds.mp hci)
  obtain ⟨L, hL⟩ := hKv.lipschitz_gauge hKn
  let w := shiftedGaussianRadialWeight c
  let A (t : ℝ) : Set (E n) := (fun x => c + x) ⁻¹' tubePart C i t
  let G (t : ℝ) : Set (E n × V n) := crossingPart C i t
  let P : ℝ≥0∞ := ∫⁻ u : S n, if 0 < gauge K (u : E n) then
      ENNReal.ofReal (w u (gauge K (u : E n))⁻¹ *
        ‖fderiv ℝ (gauge K) ((gauge K (u : E n))⁻¹ • (u : E n))‖ / gauge K (u : E n))
      else 0 ∂(volume : Measure (E n)).toSphere
  have hae := ae_hasFDerivAt_along_ray (μ := (volume : Measure (E n))) hL
    (fun r hr z => by rw [gauge_smul_of_nonneg hr, smul_eq_mul])
  have hA (t : ℝ) : MeasurableSet (A t) :=
    (measurableSet_tubePart C i t).preimage (by fun_prop)
  have hAsub (t : ℝ) : A t ⊆ cthickening (t / 2) (frontier K) :=
    fun x hx => (mem_centered_tube_iff c x (C i) t).mpr hx.1
  have hAcomp (x : E n) (hx : x ∈ frontier K) :
      ∃ U₀ ∈ 𝓝 x, ∀ᶠ t : ℝ in 𝓝[>] 0, U₀ ∩ cthickening (t / 2) (frontier K) ⊆ A t := by
    let e := Homeomorph.addLeft c
    have hx' : e x ∈ frontier (C i) := by
      change x ∈ e ⁻¹' frontier (C i)
      rw [e.preimage_frontier]
      exact hx
    obtain ⟨U, hU, havoid⟩ := exists_nhds_avoiding_other_tubes hc hd hx'
    refine ⟨e ⁻¹' U, e.continuous.continuousAt hU, ?_⟩
    filter_upwards [havoid] with t ht y hy
    refine ⟨(mem_centered_tube_iff c y (C i) t).mp hy.2, ?_⟩
    intro hyUnion
    obtain ⟨j, hj⟩ := mem_iUnion.mp hyUnion
    exact ht (e y) hy.1 j j.2.ne hj
  refine ⟨P, ?_, ?_⟩
  · refine (tendsto_gaussian_shifted_frontier_mask
      hn c hKv hKn hL hae hA hAsub hAcomp).congr fun t => ?_
    suffices hset : {z : V n | (WithLp.toLp 2 z : E n) - c ∈ A t} =
        {z : V n | WithLp.toLp 2 z ∈ tubePart C i t} by rw [hset]
    ext z
    change c + ((WithLp.toLp 2 z : E n) - c) ∈ tubePart C i t ↔
      WithLp.toLp 2 z ∈ tubePart C i t
    have hcancel : c + ((WithLp.toLp 2 z : E n) - c) = WithLp.toLp 2 z := by abel
    rw [hcancel]
  · have hG (t : ℝ) : MeasurableSet (G t) := measurableSet_crossingPart hc i t
    have hcomp := eventually_ownedCrossing_onRay hc hd i c hKv hKn rfl hL
    have hGsub (t : ℝ) (z : S n × V n) :
        crossingSection G c t z ⊆ onRayCrossing (gauge K) c t z := by
      intro r hr h
      have hKclosed : IsClosed K := (hc i).preimage (by fun_prop)
      have hlevel (x : E n) : gauge K x ≤ 1 ↔ c + x ∈ C i := by
        rw [gauge_le_one_iff_mem_closure hKv hKn, hKclosed.closure_eq]
        rfl
      apply ownedCrossing_subset_crossing C i Prod.fst (surfaceRotatedEndpoint t) hr.2
      have hcancel (x : E n) : c + (x - c) = x := by abel
      simpa only [hlevel, surfaceRotatedEndpoint, hcancel] using h
    exact tendsto_gaussian_crossing_mask hn c hKv hKn hL hG hGsub hcomp

private lemma mass_iUnion_pullback {ι X Y : Type*} [Fintype ι] [MeasurableSpace X]
    [MeasurableSpace Y] {D : ι → Set Y} (hD : ∀ i, MeasurableSet (D i))
    (hd : Pairwise (fun i j => Disjoint (D i) (D j))) (μ : Measure X)
    {f : X → Y} (hf : Measurable f) :
    μ (f ⁻¹' ⋃ i, D i) = ∑ i, μ (f ⁻¹' D i) := by
  rw [preimage_iUnion, measure_iUnion
    (fun i j hij => (hd hij).preimage f) (fun i => (hD i).preimage hf), tsum_fintype]

/-- The normalized Euclidean frontier tube of a finite disjoint union of
closed convex sets with nonempty interiors converges to the rotation perimeter
in positive dimension.
[OD14, §11.4, discussion of (11.13)]

**Proof sketch.** Split the tube according to the least-index component it
meets. Split the rotation disagreement according to the component containing
the inside endpoint. Each component has the same limit for its assigned tube
and rotation terms. Summing these limits gives the rotation perimeter. -/
theorem tendsto_gaussian_convex_union_frontier {n m : ℕ} (hn : 0 < n)
    (C : Fin m → Set (V n)) (hc : ∀ i, IsClosed (C i)) (hv : ∀ i, Convex ℝ (C i))
    (hi : ∀ i, (interior (C i)).Nonempty) (hd : Pairwise (fun i j => Disjoint (C i) (C j))) :
    Tendsto (fun t : ℝ => γ {x : V n | EMetric.infEdist (WithLp.toLp 2 x : E n)
      ((WithLp.toLp 2) '' frontier (⋃ j, C j)) ≤ ENNReal.ofReal (t / 2)} / ENNReal.ofReal t)
      (𝓝[>] 0) (𝓝 (gaussianSurfaceArea (⋃ j, C j))) := (by
  classical
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  let B (i : Fin m) : Set (E n) := Set.image e (C i)
  have hBc : ∀ i, IsClosed (B i) := fun i => e.toHomeomorph.isClosedMap _ (hc i)
  have hBv : ∀ i, Convex ℝ (B i) := fun i => (hv i).linear_image e.toLinearMap
  have hBi (i : Fin m) : (interior (B i)).Nonempty := by
    change (interior (Set.image e.toHomeomorph (C i))).Nonempty
    rw [← e.toHomeomorph.image_interior]
    exact (hi i).image e
  have hBd : Pairwise (fun i j => Disjoint (B i) (B j)) :=
    fun i j hij => (hd hij).image e.injective.injOn (subset_univ _) (subset_univ _)
  have hBunion : (⋃ i, B i) = Set.image e (⋃ i, C i) := image_iUnion.symm
  choose P htube hcross using component_tube_crossing_limits hn B hBc hBv hBi hBd
  have hF : Set.image (WithLp.toLp 2) (frontier (⋃ i, C i)) = ⋃ i, frontier (B i) := by
    change Set.image e.toHomeomorph (frontier (⋃ i, C i)) = _
    rw [e.toHomeomorph.image_frontier]
    change frontier (Set.image e (⋃ i, C i)) = _
    rw [← hBunion, frontier_iUnion_of_pairwise_disjoint B hBc hBd]
  have ht := tendsto_finset_sum Finset.univ (fun i _ => htube i)
  have hTube : Tendsto (fun t : ℝ => γ {x : V n | EMetric.infEdist (WithLp.toLp 2 x : E n)
        (Set.image (WithLp.toLp 2) (frontier (⋃ j, C j))) ≤ ENNReal.ofReal (t / 2)} / ENNReal.ofReal t)
      (𝓝[>] 0) (𝓝 (∑ i, P i)) := by
    refine ht.congr fun t => ?_
    have hu : (⋃ i, tubePart B i t) = cthickening (t / 2) (⋃ i, frontier (B i)) := by
      rw [iUnion_ownedPart, cthickening_iUnion_finite]
    rw [hF]
    change (∑ i, γ (e ⁻¹' tubePart B i t) / ENNReal.ofReal t) =
      γ (e ⁻¹' cthickening (t / 2) (⋃ i, frontier (B i))) / ENNReal.ofReal t
    rw [← hu, mass_iUnion_pullback (fun i => measurableSet_tubePart B i t)
      (pairwiseDisjoint_ownedPart _) _ e.continuous.measurable]
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have hRot : Tendsto (fun t : ℝ =>
      ENNReal.ofReal (Real.sqrt (Real.pi / 2) * rotationSensitivity (⋃ j, C j) t / t))
      (𝓝[>] 0) (𝓝 (∑ i, P i)) := by
    refine (tendsto_finset_sum Finset.univ (fun i _ => hcross i)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos : 0 < t := mem_Ioi.mp ht
    let f : (V n × V n) → (E n × V n) := fun z => (e z.1, z.2)
    have hf : Measurable f := (e.continuous.measurable.comp measurable_fst).prodMk measurable_snd
    have hD : f ⁻¹' (⋃ i, crossingPart B i t) =
        {z : V n × V n | ¬ (z.1 ∈ ⋃ j, C j ↔
          (fun i => Real.cos t * z.1 i + Real.sin t * z.2 i) ∈ ⋃ j, C j)} := by
      unfold crossingPart
      rw [iUnion_ownedCrossing, hBunion]
      ext z
      have hq : surfaceRotatedEndpoint t (f z) =
          e (fun i => Real.cos t * z.1 i + Real.sin t * z.2 i) := by
        change Real.cos t • e z.1 + Real.sin t • e z.2 =
          e (Real.cos t • z.1 + Real.sin t • z.2)
        rw [map_add, map_smul, map_smul]
      simp only [mem_preimage, mem_setOf_eq, hq, f, e.injective.mem_set_image]
    rw [rotationSensitivity_eq, ENNReal.ofReal_div_of_pos hpos,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_toReal (measure_ne_top _ _), ← hD,
      mass_iUnion_pullback (fun i => measurableSet_crossingPart hBc i t)
        (pairwiseDisjoint_ownedCrossing hBd _ _) _ hf]
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rfl
  have hArea := surfaceArea_rotation_limit (MeasurableSet.iUnion fun i => (hc i).measurableSet)
  rwa [tendsto_nhds_unique hRot hArea] at hTube
)

end BooleanAnalysis.GaussianSpace.ConvexSurface
