/-
Copyright (c) 2026 Angela Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Angela Wu
-/

import TCSlib.GraphTheory.Flow.Network
import Mathlib.Data.Fintype.Card

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# s-t Cuts, Flow-Cut Identity, and Weak Duality

This module defines `s`-`t` cuts in a `FlowNetwork`, cut capacity, and net flow crossing a
cut. We establish the fundamental flow-cut identity (`flowValue N f = netFlowAcross N f C`),
weak duality (`flowValue N f ≤ cutCapacity N C`), and complementary slackness characterizing
when a flow saturates a cut.

## Main definitions

- `TCSlib.GraphTheory.Flow.STCut`: an `s`-`t` cut specified by its source-side vertex set
  `S : Finset V` containing `N.source` and excluding `N.sink`.
- `TCSlib.GraphTheory.Flow.STCut.sourceCut`: the singleton cut `{N.source}`.
- `TCSlib.GraphTheory.Flow.cutCapacity`: total capacity of arcs leaving `C.S` into `C.Sᶜ`.
- `TCSlib.GraphTheory.Flow.netFlowAcross`: total net flow leaving `C.S` into `C.Sᶜ`.

## Main results

- `TCSlib.GraphTheory.Flow.sum_internal_eq_zero`: internal flow inside any subset `A`
  cancels to `0` by skew-symmetry.
- `TCSlib.GraphTheory.Flow.flowValue_eq_netFlowAcross`: the value of any feasible flow
  equals the net flow crossing any `s`-`t` cut.
- `TCSlib.GraphTheory.Flow.flowValue_le_cutCapacity`: weak duality — every feasible flow
  has value at most the capacity of every `s`-`t` cut.
- `TCSlib.GraphTheory.Flow.flowValue_eq_cutCapacity_iff`: a flow achieves equality with a
  cut if and only if every forward arc across the cut is saturated (`f.val u v = N.cap u v`).
- `TCSlib.GraphTheory.Flow.isMaxFlow_of_eq_cutCapacity`: equality with any cut certifies
  maximum flow.
- `TCSlib.GraphTheory.Flow.isMinCut_of_eq_flowValue`: equality with any flow certifies
  minimum cut.

## References

- [FF56] L. R. Ford and D. R. Fulkerson, *Maximal flow through a network*,
  Canadian Journal of Mathematics 8 (1956), 399–404.
- [CLRS22] T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein,
  *Introduction to Algorithms*, 4th ed., MIT Press, 2022, Chapter 24.
-/

namespace TCSlib.GraphTheory.Flow

/-- An `s`-`t` cut in a flow network `N`, given by the finite set `S` of vertices on the
source side. -/
structure STCut {V : Type*} (N : FlowNetwork V) where
  /-- Vertices on the source side of the cut. -/
  S : Finset V
  /-- The source belongs to `S`. -/
  source_mem : N.source ∈ S
  /-- The sink does not belong to `S`. -/
  sink_not_mem : N.sink ∉ S

section CutLemmas

variable {V : Type*}

/-- Two `s`-`t` cuts with identical source-side sets are equal. -/
lemma STCut.ext {N : FlowNetwork V} {C₁ C₂ : STCut N} (h : C₁.S = C₂.S) : C₁ = C₂ := by
  cases C₁; cases C₂
  congr

/-- The trivial cut isolating only `N.source`. -/
def STCut.sourceCut (N : FlowNetwork V) : STCut N where
  S := {N.source}
  source_mem := Finset.mem_singleton_self N.source
  sink_not_mem := by
    rw [Finset.mem_singleton]
    exact N.source_ne_sink.symm

/-- The source-side vertex set of `STCut.sourceCut N` is `{N.source}`. -/
lemma STCut.sourceCut_S (N : FlowNetwork V) : (STCut.sourceCut N).S = {N.source} := rfl

/-- The sum of flow values internally within any vertex subset `A` vanishes by
skew-symmetry. -/
lemma sum_internal_eq_zero [Fintype V] (N : FlowNetwork V) (f : NetFlow N) (A : Finset V) :
    ∑ u ∈ A, ∑ v ∈ A, f.val u v = 0 := by
  have hswap : ∑ u ∈ A, ∑ v ∈ A, f.val u v = ∑ v ∈ A, ∑ u ∈ A, f.val u v :=
    Finset.sum_comm
  have hneg : ∑ v ∈ A, ∑ u ∈ A, f.val u v = -(∑ u ∈ A, ∑ v ∈ A, f.val u v) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact f.skew v u
  linarith

variable [Fintype V] [DecidableEq V]

/-- The capacity of an `s`-`t` cut `C`: total capacity of directed arcs from `C.S` to
`C.Sᶜ`. -/
def cutCapacity (N : FlowNetwork V) (C : STCut N) : ℕ :=
  ∑ u ∈ C.S, ∑ v ∈ C.Sᶜ, N.cap u v

/-- Unfolding lemma for `cutCapacity`. -/
lemma cutCapacity_eq (N : FlowNetwork V) (C : STCut N) :
    cutCapacity N C = ∑ u ∈ C.S, ∑ v ∈ C.Sᶜ, N.cap u v := rfl

/-- The net flow crossing an `s`-`t` cut `C` from `C.S` to `C.Sᶜ`. -/
def netFlowAcross (N : FlowNetwork V) (f : NetFlow N) (C : STCut N) : ℤ :=
  ∑ u ∈ C.S, ∑ v ∈ C.Sᶜ, f.val u v

/-- Unfolding lemma for `netFlowAcross`. -/
lemma netFlowAcross_eq (N : FlowNetwork V) (f : NetFlow N) (C : STCut N) :
    netFlowAcross N f C = ∑ u ∈ C.S, ∑ v ∈ C.Sᶜ, f.val u v := rfl

/-- Summing `netOutflow` over the source side `C.S` of any `s`-`t` cut recovers
`flowValue N f`. -/
lemma flowValue_eq_sum_netOutflow_cut (N : FlowNetwork V) (f : NetFlow N) (C : STCut N) :
    flowValue N f = ∑ u ∈ C.S, netOutflow N f u := by
  rw [← Finset.add_sum_erase C.S (netOutflow N f) C.source_mem]
  have hrest : ∑ u ∈ C.S.erase N.source, netOutflow N f u = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.mem_erase] at hu
    have ht : u ≠ N.sink := fun h => C.sink_not_mem (h ▸ hu.2)
    exact netOutflow_of_ne N f hu.1 ht
  rw [hrest, add_zero, flowValue_eq_netOutflow_source]

/-- Flow-cut identity: the value of any feasible flow equals the net flow crossing any
`s`-`t` cut `C`. -/
theorem flowValue_eq_netFlowAcross (N : FlowNetwork V) (f : NetFlow N) (C : STCut N) :
    flowValue N f = netFlowAcross N f C := by
  rw [flowValue_eq_sum_netOutflow_cut N f C, netFlowAcross_eq]
  have hsplit : ∑ u ∈ C.S, netOutflow N f u =
      ∑ u ∈ C.S, (∑ v ∈ C.S, f.val u v + ∑ v ∈ C.Sᶜ, f.val u v) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [netOutflow_eq, Finset.sum_add_sum_compl]
  rw [hsplit, Finset.sum_add_distrib, sum_internal_eq_zero N f C.S, zero_add]

/-- Weak duality: the value of every feasible flow is at most the capacity of every
`s`-`t` cut. -/
theorem flowValue_le_cutCapacity (N : FlowNetwork V) (f : NetFlow N) (C : STCut N) :
    flowValue N f ≤ (cutCapacity N C : ℤ) := by
  rw [flowValue_eq_netFlowAcross N f C, netFlowAcross_eq, cutCapacity_eq, Nat.cast_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum fun v _ => f.cap_le u v

/-- Complementary slackness: a feasible flow achieves the capacity of an `s`-`t` cut `C`
if and only if every directed arc from `C.S` to `C.Sᶜ` is saturated (`f.val u v = N.cap u v`).

**Proof sketch.**
Rewrite `(cutCapacity N C : ℤ) - flowValue N f` as the double sum of non-negative slacks
`(N.cap u v : ℤ) - f.val u v` over `u ∈ C.S` and `v ∈ C.Sᶜ`. A sum of non-negative integers
vanishes if and only if every summand vanishes. -/
theorem flowValue_eq_cutCapacity_iff (N : FlowNetwork V) (f : NetFlow N) (C : STCut N) :
    flowValue N f = (cutCapacity N C : ℤ) ↔
      ∀ u ∈ C.S, ∀ v ∈ C.Sᶜ, f.val u v = (N.cap u v : ℤ) := by
  have hdiff : (cutCapacity N C : ℤ) - flowValue N f =
      ∑ u ∈ C.S, ∑ v ∈ C.Sᶜ, ((N.cap u v : ℤ) - f.val u v) := by
    rw [flowValue_eq_netFlowAcross N f C, netFlowAcross_eq, cutCapacity_eq, Nat.cast_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
  have hnonneg : ∀ u ∈ C.S, ∀ v ∈ C.Sᶜ, (0 : ℤ) ≤ (N.cap u v : ℤ) - f.val u v := by
    intro u _ v _
    have h := f.cap_le u v
    linarith
  constructor
  · intro heq u hu v hv
    have hzero : ∑ u' ∈ C.S, ∑ v' ∈ C.Sᶜ, ((N.cap u' v' : ℤ) - f.val u' v') = 0 := by
      linarith
    have houter : ∑ v' ∈ C.Sᶜ, ((N.cap u v' : ℤ) - f.val u v') = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u' hu' =>
        Finset.sum_nonneg fun v' hv' => hnonneg u' hu' v' hv').mp hzero u hu
    have hinner : (N.cap u v : ℤ) - f.val u v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v' hv' => hnonneg u hu v' hv').mp houter v hv
    linarith
  · intro hsat
    have hzero : ∑ u ∈ C.S, ∑ v ∈ C.Sᶜ, ((N.cap u v : ℤ) - f.val u v) = 0 := by
      refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
      rw [hsat u hu v hv, sub_self]
    linarith

/-- If a feasible flow matches the capacity of some `s`-`t` cut, then it is a maximum
flow. -/
theorem isMaxFlow_of_eq_cutCapacity (N : FlowNetwork V) (f : NetFlow N) (C : STCut N)
    (heq : flowValue N f = (cutCapacity N C : ℤ)) :
    ∀ f' : NetFlow N, flowValue N f' ≤ flowValue N f := by
  intro f'
  rw [heq]
  exact flowValue_le_cutCapacity N f' C

/-- If an `s`-`t` cut matches the value of some feasible flow, then it is a minimum cut. -/
theorem isMinCut_of_eq_flowValue (N : FlowNetwork V) (f : NetFlow N) (C : STCut N)
    (heq : flowValue N f = (cutCapacity N C : ℤ)) :
    ∀ C' : STCut N, cutCapacity N C ≤ cutCapacity N C' := by
  intro C'
  have hle : (cutCapacity N C : ℤ) ≤ (cutCapacity N C' : ℤ) := by
    rw [← heq]
    exact flowValue_le_cutCapacity N f C'
  exact Int.ofNat_le.mp hle

end CutLemmas

section Example

private def cutExampleNetwork : FlowNetwork (Fin 3) where
  cap
    | 0, 1 => 3
    | 1, 2 => 2
    | 0, 2 => 1
    | _, _ => 0
  source := 0
  sink := 2
  source_ne_sink := by decide

private def cutExampleFlow : NetFlow cutExampleNetwork where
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

private def cutExampleCut : STCut cutExampleNetwork where
  S := {0, 1}
  source_mem := by decide
  sink_not_mem := by decide

private lemma cutExample_optimal :
    ∀ f' : NetFlow cutExampleNetwork, flowValue cutExampleNetwork f' ≤ 3 := by
  have heq : flowValue cutExampleNetwork cutExampleFlow =
      (cutCapacity cutExampleNetwork cutExampleCut : ℤ) := by decide
  have hval : flowValue cutExampleNetwork cutExampleFlow = 3 := by decide
  intro f'
  rw [← hval]
  exact isMaxFlow_of_eq_cutCapacity cutExampleNetwork cutExampleFlow cutExampleCut heq f'

end Example

end TCSlib.GraphTheory.Flow
