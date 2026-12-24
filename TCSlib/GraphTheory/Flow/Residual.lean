/-
Copyright (c) 2026 Angela Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Angela Wu
-/

import TCSlib.GraphTheory.Flow.Cut

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Residual Networks, Simple Augmenting Paths, and Flow Augmentation

This module defines the residual capacity `resCap N f u v = N.cap u v - f.val u v`,
residual reachability, the reachable `s`-`t` cut when the sink is unreachable, simple
augmenting paths (`List.Nodup`), bottleneck capacities, and computable flow augmentation
along an augmenting path.

## Main definitions

- `TCSlib.GraphTheory.Flow.resCap`: residual capacity `(N.cap u v : ℤ) - f.val u v`.
- `TCSlib.GraphTheory.Flow.resAdj`: residual adjacency predicate `0 < resCap N f u v`.
- `TCSlib.GraphTheory.Flow.resReach`: reflexive-transitive reachability in the residual
  graph.
- `TCSlib.GraphTheory.Flow.reachableCut`: the `s`-`t` cut of vertices reachable from
  `N.source` in the residual graph whenever `N.sink` is unreachable.
- `TCSlib.GraphTheory.Flow.pathArcs`: consecutive directed arcs `(u, v)` of a vertex list.
- `TCSlib.GraphTheory.Flow.IsAugmentingPath`: a simple (`List.Nodup`) directed path from
  `N.source` to `N.sink` along strictly positive residual arcs.
- `TCSlib.GraphTheory.Flow.arcsBottleneck`: minimum residual capacity along a list of arcs.
- `TCSlib.GraphTheory.Flow.pathBottleneck`: bottleneck residual capacity of a path.
- `TCSlib.GraphTheory.Flow.arcDelta`: skew-symmetric flow update for a single directed arc.
- `TCSlib.GraphTheory.Flow.pathDelta`: skew-symmetric flow update summed along a path.
- `TCSlib.GraphTheory.Flow.augmentFlow`: computable feasible flow obtained by augmenting
  `f` along a simple augmenting path `p` by `pathBottleneck N f p`.

## Main results

- `TCSlib.GraphTheory.Flow.flowValue_eq_cutCapacity_of_not_resReach`: if `N.sink` is
  unreachable from `N.source` in the residual graph, then `flowValue N f` equals the
  capacity of `reachableCut N f hno`.
- `TCSlib.GraphTheory.Flow.pathBottleneck_pos`: every augmenting path has bottleneck
  capacity at least `1`.
- `TCSlib.GraphTheory.Flow.flowValue_augmentFlow`: augmenting along `p` increases the flow
  value by exactly `pathBottleneck N f p`.
- `TCSlib.GraphTheory.Flow.flowValue_lt_augmentFlow`: augmenting along `p` strictly
  increases the integer flow value by at least `1`.

## References

- [FF56] L. R. Ford and D. R. Fulkerson, *Maximal flow through a network*,
  Canadian Journal of Mathematics 8 (1956), 399–404.
- [CLRS22] T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein,
  *Introduction to Algorithms*, 4th ed., MIT Press, 2022, Chapter 24.
-/

namespace TCSlib.GraphTheory.Flow

section ResidualGraph

variable {V : Type*} [Fintype V]

/-- Residual capacity of the directed arc `(u, v)` under flow `f`. -/
def resCap (N : FlowNetwork V) (f : NetFlow N) (u v : V) : ℤ :=
  (N.cap u v : ℤ) - f.val u v

/-- Unfolding lemma for `resCap`. -/
lemma resCap_eq (N : FlowNetwork V) (f : NetFlow N) (u v : V) :
    resCap N f u v = (N.cap u v : ℤ) - f.val u v := rfl

/-- Residual capacities are always non-negative. -/
lemma resCap_nonneg (N : FlowNetwork V) (f : NetFlow N) (u v : V) :
    0 ≤ resCap N f u v := by
  rw [resCap_eq]
  have h := f.cap_le u v
  linarith

/-- Residual capacity vanishes if and only if the arc is saturated. -/
lemma resCap_eq_zero_iff (N : FlowNetwork V) (f : NetFlow N) (u v : V) :
    resCap N f u v = 0 ↔ f.val u v = (N.cap u v : ℤ) := by
  rw [resCap_eq]
  constructor <;> intro h <;> linarith

/-- Directed adjacency in the residual graph: strictly positive residual capacity. -/
def resAdj (N : FlowNetwork V) (f : NetFlow N) (u v : V) : Prop :=
  0 < resCap N f u v

/-- Unfolding lemma for `resAdj`. -/
lemma resAdj_iff (N : FlowNetwork V) (f : NetFlow N) (u v : V) :
    resAdj N f u v ↔ 0 < resCap N f u v := Iff.rfl

/-- Reflexive-transitive reachability in the residual graph of `(N, f)`. -/
def resReach (N : FlowNetwork V) (f : NetFlow N) : V → V → Prop :=
  Relation.ReflTransGen (resAdj N f)

/-- Reachability in the residual graph is reflexive. -/
lemma resReach_refl (N : FlowNetwork V) (f : NetFlow N) (u : V) :
    resReach N f u u :=
  Relation.ReflTransGen.refl

/-- One residual step extends residual reachability. -/
lemma resReach_tail (N : FlowNetwork V) (f : NetFlow N) {u v w : V}
    (huv : resReach N f u v) (hvw : resAdj N f v w) :
    resReach N f u w :=
  Relation.ReflTransGen.tail huv hvw

/-- The `s`-`t` cut formed by all vertices reachable from `N.source` in the residual graph
when `N.sink` is unreachable. -/
noncomputable def reachableCut [DecidableEq V] (N : FlowNetwork V) (f : NetFlow N)
    (hno : ¬ resReach N f N.source N.sink) : STCut N where
  S := @Finset.filter V (fun v => resReach N f N.source v) (Classical.decPred _) Finset.univ
  source_mem := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact resReach_refl N f N.source
  sink_not_mem := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hno

/-- Membership characterization for `reachableCut`. -/
lemma mem_reachableCut_iff [DecidableEq V] (N : FlowNetwork V) (f : NetFlow N)
    (hno : ¬ resReach N f N.source N.sink) (v : V) :
    v ∈ (reachableCut N f hno).S ↔ resReach N f N.source v := by
  simp [reachableCut]

/-- If `N.sink` is unreachable from `N.source` in the residual graph, then `flowValue N f`
equals the capacity of `reachableCut N f hno` (and hence `f` is a maximum flow and
`reachableCut N f hno` is a minimum cut). -/
theorem flowValue_eq_cutCapacity_of_not_resReach [DecidableEq V]
    (N : FlowNetwork V) (f : NetFlow N) (hno : ¬ resReach N f N.source N.sink) :
    flowValue N f = (cutCapacity N (reachableCut N f hno) : ℤ) := by
  rw [flowValue_eq_cutCapacity_iff]
  intro u hu v hv
  rw [mem_reachableCut_iff] at hu
  rw [Finset.mem_compl, mem_reachableCut_iff] at hv
  have hnot_adj : ¬ resAdj N f u v := fun hadj => hv (resReach_tail N f hu hadj)
  have hnonneg : 0 ≤ resCap N f u v := resCap_nonneg N f u v
  rw [resAdj_iff, not_lt] at hnot_adj
  exact (resCap_eq_zero_iff N f u v).mp (le_antisymm hnot_adj hnonneg)

end ResidualGraph

section PathAlgebra

variable {V : Type*}

/-- Consecutive directed arcs `(u, v)` along a vertex list. -/
def pathArcs : List V → List (V × V)
  | [] => []
  | [_] => []
  | u :: v :: rest => (u, v) :: pathArcs (v :: rest)

/-- `pathArcs` on the empty list is empty. -/
lemma pathArcs_nil : pathArcs ([] : List V) = [] := rfl

/-- `pathArcs` on a singleton list is empty. -/
lemma pathArcs_singleton (u : V) : pathArcs [u] = [] := rfl

/-- `pathArcs` on a list with at least two vertices prepends the leading arc. -/
lemma pathArcs_cons_cons (u v : V) (rest : List V) :
    pathArcs (u :: v :: rest) = (u, v) :: pathArcs (v :: rest) := rfl

/-- Every endpoint of an arc in `pathArcs p` is a vertex in `p`. -/
lemma mem_of_mem_pathArcs {p : List V} {e : V × V} (he : e ∈ pathArcs p) :
    e.1 ∈ p ∧ e.2 ∈ p := by
  induction p with
  | nil => cases he
  | cons u tl ih =>
    cases tl with
    | nil => cases he
    | cons v rest =>
      rw [pathArcs_cons_cons, List.mem_cons] at he
      rcases he with rfl | htail
      · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
      · have ⟨h1, h2⟩ := ih htail
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- A path with distinct first and last vertices has at least one arc. -/
lemma pathArcs_ne_nil_of_head_ne_last {p : List V} {s t : V}
    (hs : p.head? = some s) (ht : p.getLast? = some t) (hne : s ≠ t) :
    pathArcs p ≠ [] := by
  cases p with
  | nil => simp at hs
  | cons u tl =>
    cases tl with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq] at hs
      simp only [List.getLast?_singleton, Option.some.injEq] at ht
      exact absurd (hs.symm.trans ht) hne
    | cons v rest =>
      simp [pathArcs_cons_cons]

/-- Skew-symmetric flow increment on a single directed arc `(a, b)` of magnitude `δ`. -/
def arcDelta [DecidableEq V] (a b : V) (δ : ℤ) (u v : V) : ℤ :=
  (if u = a ∧ v = b then δ else 0) - (if u = b ∧ v = a then δ else 0)

/-- Unfolding lemma for `arcDelta`. -/
lemma arcDelta_eq [DecidableEq V] (a b : V) (δ : ℤ) (u v : V) :
    arcDelta a b δ u v =
      (if u = a ∧ v = b then δ else 0) - (if u = b ∧ v = a then δ else 0) := rfl

/-- `arcDelta` is skew-symmetric in `(u, v)`. -/
lemma arcDelta_skew [DecidableEq V] (a b : V) (δ : ℤ) (u v : V) :
    arcDelta a b δ u v = -arcDelta a b δ v u := by
  rw [arcDelta_eq, arcDelta_eq]
  have h1 : (v = b ∧ u = a) ↔ (u = a ∧ v = b) := and_comm
  have h2 : (v = a ∧ u = b) ↔ (u = b ∧ v = a) := and_comm
  simp only [h1, h2]
  split_ifs <;> omega

/-- Summing `arcDelta a b δ x w` over all `w : V` gives `+δ` at `x = a`, `-δ` at `x = b`,
and `0` elsewhere (or `0` if `a = b`). -/
lemma sum_arcDelta [Fintype V] [DecidableEq V] (a b : V) (δ : ℤ) (x : V) :
    ∑ w : V, arcDelta a b δ x w =
      (if x = a then δ else 0) - (if x = b then δ else 0) := by
  simp only [arcDelta_eq, Finset.sum_sub_distrib]
  have h1 : ∑ w : V, (if x = a ∧ w = b then δ else 0) = if x = a then δ else 0 := by
    by_cases hx : x = a
    · subst hx; simp
    · simp [hx]
  have h2 : ∑ w : V, (if x = b ∧ w = a then δ else 0) = if x = b then δ else 0 := by
    by_cases hx : x = b
    · subst hx; simp
    · simp [hx]
  rw [h1, h2]

/-- Total skew-symmetric flow increment summed over all arcs of a vertex path `p`. -/
def pathDelta [DecidableEq V] (p : List V) (δ : ℤ) (u v : V) : ℤ :=
  ((pathArcs p).map fun e => arcDelta e.1 e.2 δ u v).sum

/-- `pathDelta` on a list of fewer than two vertices is zero. -/
lemma pathDelta_nil [DecidableEq V] (δ : ℤ) (u v : V) :
    pathDelta ([] : List V) δ u v = 0 := rfl

/-- `pathDelta` on a singleton path is zero. -/
lemma pathDelta_singleton [DecidableEq V] (a : V) (δ : ℤ) (u v : V) :
    pathDelta [a] δ u v = 0 := rfl

/-- Recurrence for `pathDelta` on a path with at least two vertices. -/
lemma pathDelta_cons_cons [DecidableEq V] (a b : V) (rest : List V) (δ : ℤ) (u v : V) :
    pathDelta (a :: b :: rest) δ u v =
      arcDelta a b δ u v + pathDelta (b :: rest) δ u v := rfl

/-- `pathDelta` is skew-symmetric in `(u, v)`. -/
lemma pathDelta_skew [DecidableEq V] (p : List V) (δ : ℤ) (u v : V) :
    pathDelta p δ u v = -pathDelta p δ v u := by
  induction p with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b rest =>
      rw [pathDelta_cons_cons, pathDelta_cons_cons, arcDelta_skew, ih]
      linarith

/-- Telescoping outflow identity for `pathDelta`: the net outflow of `pathDelta p δ` at
vertex `x` equals `+δ` at the start vertex, `-δ` at the end vertex, and `0` at every
intermediate vertex.

**Proof sketch.**
Induct on the vertex list `p`. The singleton base case vanishes identically. For
`a :: b :: rest`, split `pathDelta` into `arcDelta a b δ` plus `pathDelta (b :: rest)`;
the intermediate `±(if x = b then δ else 0)` terms cancel directly. -/
lemma sum_pathDelta [Fintype V] [DecidableEq V] {p : List V} {s t : V}
    (hs : p.head? = some s) (ht : p.getLast? = some t) (δ : ℤ) (x : V) :
    ∑ w : V, pathDelta p δ x w =
      (if x = s then δ else 0) - (if x = t then δ else 0) := by
  induction p generalizing s with
  | nil => simp at hs
  | cons a tl ih =>
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at ht
      subst ht
      simp [pathDelta_singleton]
    | cons b rest =>
      have ht' : (b :: rest).getLast? = some t := by
        simpa [List.getLast?_cons_cons] using ht
      have hrec : ∑ w : V, pathDelta (a :: b :: rest) δ x w =
          (∑ w : V, arcDelta a b δ x w) + ∑ w : V, pathDelta (b :: rest) δ x w := by
        rw [← Finset.sum_add_distrib]
        rfl
      rw [hrec, sum_arcDelta, ih rfl ht']
      linarith

/-- Explicit formula for `pathDelta` along a simple (`List.Nodup`) path: it equals `+δ` on
forward arcs of `p`, `-δ` on reverse arcs of `p`, and `0` on all other pairs.

**Proof sketch.**
Induct on `p`. For `a :: b :: rest`, `Nodup` ensures `a ∉ b :: rest`, so `a` cannot appear
as either endpoint of any arc in `pathArcs (b :: rest)`. Hence neither `(a, b)` nor
`(b, a)` occurs in the tail, separating the head arc's contribution from the inductive
hypothesis. -/
lemma pathDelta_of_nodup [DecidableEq V] {p : List V} (hnd : p.Nodup) (δ : ℤ) (u v : V) :
    pathDelta p δ u v =
      if (u, v) ∈ pathArcs p then δ
      else if (v, u) ∈ pathArcs p then -δ
      else 0 := by
  induction p with
  | nil => simp [pathDelta_nil, pathArcs_nil]
  | cons a tl ih =>
    cases tl with
    | nil => simp [pathDelta_singleton, pathArcs_singleton]
    | cons b rest =>
      rw [List.nodup_cons] at hnd
      have ha_not_mem : a ∉ b :: rest := hnd.1
      have hnd_tl : (b :: rest).Nodup := hnd.2
      have hne_ab : a ≠ b := fun h => ha_not_mem (h ▸ List.mem_cons_self ..)
      have ha_not_tail_l : ∀ x, (a, x) ∉ pathArcs (b :: rest) := fun x h =>
        ha_not_mem (mem_of_mem_pathArcs h).1
      have ha_not_tail_r : ∀ x, (x, a) ∉ pathArcs (b :: rest) := fun x h =>
        ha_not_mem (mem_of_mem_pathArcs h).2
      rw [pathDelta_cons_cons, ih hnd_tl, pathArcs_cons_cons, arcDelta_eq]
      by_cases huv : u = a ∧ v = b
      · rcases huv with ⟨rfl, rfl⟩
        have hba : ¬ (u = v ∧ v = u) := fun h => hne_ab h.1
        simp [ha_not_tail_l, ha_not_tail_r, hba]
      · by_cases hvu : u = b ∧ v = a
        · rcases hvu with ⟨rfl, rfl⟩
          have hab : ¬ (u = v ∧ v = u) := fun h => hne_ab h.2
          have hpair_ne : (u, v) ≠ (v, u) := fun h => hne_ab (Prod.mk.inj h).2
          simp [ha_not_tail_l, ha_not_tail_r, hab, hpair_ne]
        · have hp1 : (u, v) ≠ (a, b) := fun h => huv ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
          have hp2 : (v, u) ≠ (a, b) := fun h => hvu ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩
          simp [huv, hvu, hp1, hp2]

end PathAlgebra

section Augmentation

variable {V : Type*} [Fintype V]

/-- A simple directed `s`-`t` path in the residual network of `(N, f)`. -/
structure IsAugmentingPath (N : FlowNetwork V) (f : NetFlow N) (p : List V) : Prop where
  /-- The path starts at `N.source`. -/
  head_eq : p.head? = some N.source
  /-- The path ends at `N.sink`. -/
  last_eq : p.getLast? = some N.sink
  /-- The path visits every vertex at most once. -/
  nodup : p.Nodup
  /-- Every consecutive directed arc has strictly positive residual capacity. -/
  arcs_pos : ∀ e ∈ pathArcs p, resAdj N f e.1 e.2

/-- Minimum residual capacity along a list of directed arcs (returns `0` if empty). -/
def arcsBottleneck (N : FlowNetwork V) (f : NetFlow N) : List (V × V) → ℤ
  | [] => 0
  | [e] => resCap N f e.1 e.2
  | e :: e' :: rest => min (resCap N f e.1 e.2) (arcsBottleneck N f (e' :: rest))

/-- `arcsBottleneck` on a single arc equals its residual capacity. -/
lemma arcsBottleneck_singleton (N : FlowNetwork V) (f : NetFlow N) (e : V × V) :
    arcsBottleneck N f [e] = resCap N f e.1 e.2 := rfl

/-- `arcsBottleneck` on at least two arcs takes the minimum with the head arc. -/
lemma arcsBottleneck_cons_cons (N : FlowNetwork V) (f : NetFlow N) (e e' : V × V)
    (rest : List (V × V)) :
    arcsBottleneck N f (e :: e' :: rest) =
      min (resCap N f e.1 e.2) (arcsBottleneck N f (e' :: rest)) := rfl

/-- `arcsBottleneck` is at most the residual capacity of every arc in the list. -/
lemma arcsBottleneck_le (N : FlowNetwork V) (f : NetFlow N) {arcs : List (V × V)}
    {e : V × V} (he : e ∈ arcs) :
    arcsBottleneck N f arcs ≤ resCap N f e.1 e.2 := by
  induction arcs with
  | nil => cases he
  | cons a tl ih =>
    cases tl with
    | nil =>
      rw [List.mem_singleton] at he
      subst he
      exact le_refl _
    | cons b rest =>
      rw [arcsBottleneck_cons_cons]
      rw [List.mem_cons] at he
      rcases he with rfl | hmem
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih hmem)

/-- If every arc in a non-empty list has positive residual capacity, so does
`arcsBottleneck`. -/
lemma arcsBottleneck_pos (N : FlowNetwork V) (f : NetFlow N) {arcs : List (V × V)}
    (hne : arcs ≠ []) (hpos : ∀ e ∈ arcs, 0 < resCap N f e.1 e.2) :
    0 < arcsBottleneck N f arcs := by
  induction arcs with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil =>
      exact hpos a (List.mem_cons_self ..)
    | cons b rest =>
      rw [arcsBottleneck_cons_cons]
      refine lt_min (hpos a (List.mem_cons_self ..)) ?_
      exact ih (List.cons_ne_nil _ _) fun e he => hpos e (List.mem_cons_of_mem _ he)

/-- Bottleneck residual capacity along a vertex path `p`. -/
def pathBottleneck (N : FlowNetwork V) (f : NetFlow N) (p : List V) : ℤ :=
  arcsBottleneck N f (pathArcs p)

/-- Unfolding lemma for `pathBottleneck`. -/
lemma pathBottleneck_eq (N : FlowNetwork V) (f : NetFlow N) (p : List V) :
    pathBottleneck N f p = arcsBottleneck N f (pathArcs p) := rfl

/-- Every arc of an augmenting path has residual capacity at least `pathBottleneck N f p`. -/
lemma pathBottleneck_le_resCap (N : FlowNetwork V) (f : NetFlow N) {p : List V}
    {e : V × V} (he : e ∈ pathArcs p) :
    pathBottleneck N f p ≤ resCap N f e.1 e.2 :=
  arcsBottleneck_le N f he

/-- Every augmenting path has strictly positive integer bottleneck capacity (`≥ 1`). -/
theorem pathBottleneck_pos (N : FlowNetwork V) (f : NetFlow N) {p : List V}
    (hp : IsAugmentingPath N f p) :
    0 < pathBottleneck N f p := by
  rw [pathBottleneck_eq]
  refine arcsBottleneck_pos N f ?_ hp.arcs_pos
  exact pathArcs_ne_nil_of_head_ne_last hp.head_eq hp.last_eq N.source_ne_sink

/-- Any path along positive residual arcs witnesses residual reachability from its start to
its end vertex.

**Proof sketch.**
Induct on the vertex list `p`, lifting each consecutive arc `(a, b)` via
`Relation.ReflTransGen.head`. -/
lemma resReach_of_path (N : FlowNetwork V) (f : NetFlow N) {p : List V} {s t : V}
    (hs : p.head? = some s) (ht : p.getLast? = some t)
    (harcs : ∀ e ∈ pathArcs p, resAdj N f e.1 e.2) :
    resReach N f s t := by
  induction p generalizing s with
  | nil => simp at hs
  | cons a tl ih =>
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at ht
      subst ht
      exact resReach_refl N f a
    | cons b rest =>
      have ht' : (b :: rest).getLast? = some t := by
        simpa [List.getLast?_cons_cons] using ht
      have hab : resAdj N f a b := harcs (a, b) (List.mem_cons_self ..)
      have htl : resReach N f b t :=
        ih rfl ht' fun e he => harcs e (List.mem_cons_of_mem _ he)
      exact Relation.ReflTransGen.head hab htl

/-- An augmenting path witnesses residual reachability from `N.source` to `N.sink`. -/
lemma resReach_of_isAugmentingPath (N : FlowNetwork V) (f : NetFlow N) {p : List V}
    (hp : IsAugmentingPath N f p) :
    resReach N f N.source N.sink :=
  resReach_of_path N f hp.head_eq hp.last_eq hp.arcs_pos

/-- Augmenting a feasible flow `f` along a simple augmenting path `p` by
`pathBottleneck N f p` produces a new feasible flow.

**Proof sketch.**
Skew-symmetry follows from `pathDelta_skew`. Capacity feasibility uses `pathDelta_of_nodup`
together with `pathBottleneck_le_resCap` on forward arcs and `0 < pathBottleneck N f p` on
reverse arcs. Flow conservation at intermediate vertices follows immediately from the
telescoping identity `sum_pathDelta`. -/
def augmentFlow [DecidableEq V] (N : FlowNetwork V) (f : NetFlow N) (p : List V)
    (hp : IsAugmentingPath N f p) : NetFlow N where
  val := fun u v => f.val u v + pathDelta p (pathBottleneck N f p) u v
  skew := fun u v => by
    rw [f.skew u v, pathDelta_skew p (pathBottleneck N f p) u v]
    linarith
  cap_le := fun u v => by
    rw [pathDelta_of_nodup hp.nodup]
    split_ifs with hfwd hrev
    · have hle := pathBottleneck_le_resCap N f hfwd
      rw [resCap_eq] at hle
      linarith
    · have hpos := pathBottleneck_pos N f hp
      have hcap := f.cap_le u v
      linarith
    · simpa using f.cap_le u v
  conserve := fun v hs ht => by
    rw [Finset.sum_add_distrib, f.conserve v hs ht,
      sum_pathDelta hp.head_eq hp.last_eq]
    simp [hs, ht]

/-- Pointwise value of `augmentFlow`. -/
lemma augmentFlow_val [DecidableEq V] (N : FlowNetwork V) (f : NetFlow N) (p : List V)
    (hp : IsAugmentingPath N f p) (u v : V) :
    (augmentFlow N f p hp).val u v = f.val u v + pathDelta p (pathBottleneck N f p) u v := rfl

/-- Augmenting along `p` increases `flowValue` by exactly `pathBottleneck N f p`. -/
theorem flowValue_augmentFlow [DecidableEq V] (N : FlowNetwork V) (f : NetFlow N)
    (p : List V) (hp : IsAugmentingPath N f p) :
    flowValue N (augmentFlow N f p hp) = flowValue N f + pathBottleneck N f p := by
  rw [flowValue_eq, flowValue_eq]
  simp only [augmentFlow_val, Finset.sum_add_distrib]
  rw [sum_pathDelta hp.head_eq hp.last_eq]
  simp [N.source_ne_sink]

/-- Augmenting along `p` strictly increases `flowValue` by at least `1`. -/
theorem flowValue_add_one_le_augmentFlow [DecidableEq V] (N : FlowNetwork V) (f : NetFlow N)
    (p : List V) (hp : IsAugmentingPath N f p) :
    flowValue N f + 1 ≤ flowValue N (augmentFlow N f p hp) := by
  rw [flowValue_augmentFlow]
  have hpos := pathBottleneck_pos N f hp
  omega

end Augmentation

section Example

private def resExampleNetwork : FlowNetwork (Fin 3) where
  cap
    | 0, 1 => 3
    | 1, 2 => 2
    | _, _ => 0
  source := 0
  sink := 2
  source_ne_sink := by decide

private lemma resExample_path :
    IsAugmentingPath resExampleNetwork (NetFlow.zero resExampleNetwork) [0, 1, 2] where
  head_eq := rfl
  last_eq := rfl
  nodup := by decide
  arcs_pos := by
    intro e he
    simp only [pathArcs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> (rw [resAdj_iff, resCap_eq]; decide)

private lemma resExample_augment_value :
    flowValue resExampleNetwork
      (augmentFlow resExampleNetwork (NetFlow.zero resExampleNetwork) [0, 1, 2] resExample_path) =
      2 := by
  rw [flowValue_augmentFlow, flowValue_zero, zero_add]
  decide

end Example

end TCSlib.GraphTheory.Flow
