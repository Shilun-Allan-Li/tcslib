/-
Copyright (c) 2026 Angela Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Angela Wu
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Flow Networks and Skew-Symmetric Integer Flows

This module defines capacitated directed flow networks and feasible skew-symmetric integer
flows over an arbitrary finite vertex type `V`. Using skew-symmetric integer net flows
(`f u v = -f v u`, `f u v ≤ cap u v`) handles antiparallel edges uniformly and eliminates
`Nat.sub` truncation issues in residual graphs.

## Main definitions

- `TCSlib.GraphTheory.Flow.FlowNetwork`: a directed capacitated network with distinct
  `source` and `sink`.
- `TCSlib.GraphTheory.Flow.NetFlow`: a feasible skew-symmetric integer flow satisfying
  capacity bounds and flow conservation at all intermediate vertices.
- `TCSlib.GraphTheory.Flow.NetFlow.zero`: the identically zero feasible flow.
- `TCSlib.GraphTheory.Flow.netOutflow`: the net flow leaving a vertex `v`.
- `TCSlib.GraphTheory.Flow.flowValue`: the value of a flow, defined as `netOutflow` at
  `N.source`.
- `TCSlib.GraphTheory.Flow.outCapBound`: the total outgoing capacity from `N.source`.

## Main results

- `TCSlib.GraphTheory.Flow.NetFlow.self_eq_zero`: skew-symmetry forces `f.val u u = 0`.
- `TCSlib.GraphTheory.Flow.NetFlow.neg_cap_le`: reverse capacity lower bound
  `-(N.cap v u : ℤ) ≤ f.val u v`.
- `TCSlib.GraphTheory.Flow.NetFlow.sum_all_eq_zero`: total sum of `f.val u v` over all
  pairs `(u, v)` vanishes.
- `TCSlib.GraphTheory.Flow.flowValue_eq_inflow_sink`: net outflow from `N.source` equals
  net inflow into `N.sink`.
- `TCSlib.GraphTheory.Flow.flowValue_le_outCapBound`: every feasible flow has value at most
  `outCapBound N`.

## References

- [FF56] L. R. Ford and D. R. Fulkerson, *Maximal flow through a network*,
  Canadian Journal of Mathematics 8 (1956), 399–404.
- [CLRS22] T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein,
  *Introduction to Algorithms*, 4th ed., MIT Press, 2022, Chapter 24.
-/

namespace TCSlib.GraphTheory.Flow

/-- A directed flow network on vertex type `V` with non-negative integer capacities and
distinct `source` and `sink` vertices. -/
structure FlowNetwork (V : Type*) where
  /-- Non-negative integer capacity of the directed arc `(u, v)`. -/
  cap : V → V → ℕ
  /-- Distinguished source vertex. -/
  source : V
  /-- Distinguished sink vertex. -/
  sink : V
  /-- The source and sink are distinct vertices. -/
  source_ne_sink : source ≠ sink

/-- A feasible skew-symmetric integer flow in a `FlowNetwork N`. -/
structure NetFlow {V : Type*} [Fintype V] (N : FlowNetwork V) where
  /-- Net integer flow from `u` to `v`. -/
  val : V → V → ℤ
  /-- Skew-symmetry: flow from `u` to `v` is the negation of flow from `v` to `u`. -/
  skew : ∀ u v, val u v = -val v u
  /-- Capacity constraint: net flow from `u` to `v` does not exceed `N.cap u v`. -/
  cap_le : ∀ u v, val u v ≤ (N.cap u v : ℤ)
  /-- Flow conservation at every vertex other than `source` and `sink`. -/
  conserve : ∀ v, v ≠ N.source → v ≠ N.sink → ∑ w : V, val v w = 0

section BasicLemmas

variable {V : Type*} [Fintype V] {N : FlowNetwork V}

/-- Two feasible flows with identical values on every ordered pair are equal. -/
lemma NetFlow.ext {f g : NetFlow N} (h : ∀ u v, f.val u v = g.val u v) : f = g := by
  cases f; cases g
  congr
  funext u v
  exact h u v

/-- Skew-symmetry forces the self-flow `f.val u u` to be zero. -/
lemma NetFlow.self_eq_zero (f : NetFlow N) (u : V) : f.val u u = 0 := by
  have h := f.skew u u
  linarith

/-- Skew-symmetry together with capacity bounds gives the lower bound
`-(N.cap v u : ℤ) ≤ f.val u v`. -/
lemma NetFlow.neg_cap_le (f : NetFlow N) (u v : V) : -(N.cap v u : ℤ) ≤ f.val u v := by
  have h1 := f.cap_le v u
  have h2 := f.skew u v
  linarith

/-- The sum of all directed flow entries over `V × V` vanishes by skew-symmetry. -/
lemma NetFlow.sum_all_eq_zero (f : NetFlow N) :
    ∑ u : V, ∑ v : V, f.val u v = 0 := by
  have hswap : ∑ u : V, ∑ v : V, f.val u v = ∑ v : V, ∑ u : V, f.val u v :=
    Finset.sum_comm
  have hneg : ∑ v : V, ∑ u : V, f.val u v = -(∑ u : V, ∑ v : V, f.val u v) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact f.skew v u
  linarith

/-- The identically zero feasible flow. -/
def NetFlow.zero (N : FlowNetwork V) : NetFlow N where
  val := fun _ _ => 0
  skew := fun _ _ => rfl
  cap_le := fun u v => Int.natCast_nonneg (N.cap u v)
  conserve := fun _ _ _ => by simp

/-- Value of the zero flow at any pair of vertices. -/
lemma NetFlow.zero_val (N : FlowNetwork V) (u v : V) : (NetFlow.zero N).val u v = 0 := rfl

/-- The net flow leaving vertex `v`. -/
def netOutflow (N : FlowNetwork V) (f : NetFlow N) (v : V) : ℤ :=
  ∑ w : V, f.val v w

/-- Unfolding lemma for `netOutflow`. -/
lemma netOutflow_eq (N : FlowNetwork V) (f : NetFlow N) (v : V) :
    netOutflow N f v = ∑ w : V, f.val v w := rfl

/-- Net outflow vanishes at every intermediate vertex. -/
lemma netOutflow_of_ne (N : FlowNetwork V) (f : NetFlow N) {v : V}
    (hs : v ≠ N.source) (ht : v ≠ N.sink) :
    netOutflow N f v = 0 :=
  f.conserve v hs ht

/-- Net inflow into `v` is the negation of net outflow from `v`. -/
lemma sum_inflow_eq_neg_netOutflow (N : FlowNetwork V) (f : NetFlow N) (v : V) :
    ∑ u : V, f.val u v = -netOutflow N f v := by
  rw [netOutflow_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => f.skew u v

/-- The value of a flow, defined as the net flow leaving `N.source`. -/
def flowValue (N : FlowNetwork V) (f : NetFlow N) : ℤ :=
  netOutflow N f N.source

/-- Unfolding lemma for `flowValue`. -/
lemma flowValue_eq (N : FlowNetwork V) (f : NetFlow N) :
    flowValue N f = ∑ v : V, f.val N.source v := rfl

/-- `flowValue` is `netOutflow` at `N.source`. -/
lemma flowValue_eq_netOutflow_source (N : FlowNetwork V) (f : NetFlow N) :
    flowValue N f = netOutflow N f N.source := rfl

/-- The zero flow has value `0`. -/
lemma flowValue_zero (N : FlowNetwork V) :
    flowValue N (NetFlow.zero N) = 0 := by
  simp [flowValue_eq, NetFlow.zero_val]

/-- The sum of `netOutflow` over all vertices equals `flowValue N f + netOutflow N f N.sink`.

**Proof sketch.**
Split `Finset.univ` at `N.source` and then at `N.sink` (distinct by `N.source_ne_sink`).
Every remaining vertex satisfies `netOutflow N f v = 0` by flow conservation. -/
lemma sum_netOutflow_eq_source_add_sink [DecidableEq V] (N : FlowNetwork V) (f : NetFlow N) :
    ∑ v : V, netOutflow N f v = flowValue N f + netOutflow N f N.sink := by
  have h1 : ∑ v : V, netOutflow N f v =
      netOutflow N f N.source + ∑ v ∈ Finset.univ.erase N.source, netOutflow N f v :=
    (Finset.add_sum_erase Finset.univ (netOutflow N f) (Finset.mem_univ N.source)).symm
  have ht_mem : N.sink ∈ Finset.univ.erase N.source :=
    Finset.mem_erase.mpr ⟨N.source_ne_sink.symm, Finset.mem_univ N.sink⟩
  have h2 : ∑ v ∈ Finset.univ.erase N.source, netOutflow N f v =
      netOutflow N f N.sink +
        ∑ v ∈ (Finset.univ.erase N.source).erase N.sink, netOutflow N f v :=
    (Finset.add_sum_erase (Finset.univ.erase N.source) (netOutflow N f) ht_mem).symm
  have hrest : ∑ v ∈ (Finset.univ.erase N.source).erase N.sink, netOutflow N f v = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hv
    exact netOutflow_of_ne N f hv.2.1 hv.1
  rw [h1, h2, hrest, add_zero, flowValue_eq_netOutflow_source]

/-- Net outflow from `N.source` equals net inflow into `N.sink`. -/
theorem flowValue_eq_inflow_sink [DecidableEq V] (N : FlowNetwork V) (f : NetFlow N) :
    flowValue N f = ∑ u : V, f.val u N.sink := by
  have hzero : ∑ v : V, netOutflow N f v = 0 := f.sum_all_eq_zero
  rw [sum_netOutflow_eq_source_add_sink] at hzero
  rw [sum_inflow_eq_neg_netOutflow]
  linarith

/-- Total outgoing capacity from `N.source`, serving as a natural-number upper bound on
every feasible flow value. -/
def outCapBound (N : FlowNetwork V) : ℕ :=
  ∑ v : V, N.cap N.source v

/-- Unfolding lemma for `outCapBound`. -/
lemma outCapBound_eq (N : FlowNetwork V) :
    outCapBound N = ∑ v : V, N.cap N.source v := rfl

/-- Every feasible flow has value at most `outCapBound N`. -/
theorem flowValue_le_outCapBound (N : FlowNetwork V) (f : NetFlow N) :
    flowValue N f ≤ (outCapBound N : ℤ) := by
  rw [flowValue_eq, outCapBound_eq, Nat.cast_sum]
  exact Finset.sum_le_sum fun v _ => f.cap_le N.source v

end BasicLemmas

section Example

private def sampleNetwork : FlowNetwork (Fin 3) where
  cap
    | 0, 1 => 3
    | 1, 2 => 2
    | 0, 2 => 1
    | _, _ => 0
  source := 0
  sink := 2
  source_ne_sink := by decide

private def sampleFlow : NetFlow sampleNetwork where
  val
    | 0, 1 => 2
    | 1, 0 => -2
    | 1, 2 => 2
    | 2, 1 => -2
    | 0, 2 => 1
    | 2, 0 => -1
    | _, _ => 0
  skew := by decide
  cap_le := by decide
  conserve := by decide

private lemma sampleFlow_value : flowValue sampleNetwork sampleFlow = 3 := by
  decide

end Example

end TCSlib.GraphTheory.Flow
