/-
Copyright (c) 2026 Angela Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Angela Wu
-/

import TCSlib.GraphTheory.Flow.Search

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Ford–Fulkerson Algorithm and the Max-Flow Min-Cut Theorem

This module implements the executable integer Ford–Fulkerson algorithm using fuel-bounded
recursion (`ffAux`) with a separate termination proof, avoiding coupled `termination_by`
obligations while preserving instant `#eval` / `decide` computability. From termination and
residual-cut duality we derive the Augmenting Path Theorem, the Max-Flow Min-Cut Theorem,
and the Integrality Theorem over any finite vertex type `V`.

## Main definitions

- `TCSlib.GraphTheory.Flow.ffAux`: fuel-bounded Ford–Fulkerson augmentation loop.
- `TCSlib.GraphTheory.Flow.fordFulkerson`: computable integer Ford–Fulkerson algorithm
  initialized at `NetFlow.zero N` with fuel `outCapBound N`.

## Main results

- `TCSlib.GraphTheory.Flow.ffAux_flowValue_le`: `ffAux` never decreases flow value.
- `TCSlib.GraphTheory.Flow.ffAux_not_resReach`: with sufficient fuel
  `(outCapBound N : ℤ) ≤ flowValue N f + fuel`, `ffAux` terminates at a flow with no
  residual `s`-`t` path.
- `TCSlib.GraphTheory.Flow.fordFulkerson_not_resReach`: over any covering list `verts`,
  `fordFulkerson N verts` admits no residual `s`-`t` path.
- `TCSlib.GraphTheory.Flow.fordFulkerson_eq_minCut`: `fordFulkerson N verts` attains the
  capacity of its reachable `s`-`t` cut.
- `TCSlib.GraphTheory.Flow.fordFulkerson_isMaxFlow`: `fordFulkerson N verts` is a maximum
  feasible integer flow.
- `TCSlib.GraphTheory.Flow.isMaxFlow_iff_not_resReach`: Augmenting Path Theorem — a flow
  is maximum if and only if `N.sink` is unreachable from `N.source` in the residual graph.
- `TCSlib.GraphTheory.Flow.max_flow_eq_min_cut`: Max-Flow Min-Cut Theorem (with
  integrality) — every integer-capacitated flow network admits a maximum integer flow and a
  minimum `s`-`t` cut of equal value.

## References

- [FF56] L. R. Ford and D. R. Fulkerson, *Maximal flow through a network*,
  Canadian Journal of Mathematics 8 (1956), 399–404.
- [CLRS22] T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein,
  *Introduction to Algorithms*, 4th ed., MIT Press, 2022, Chapter 24.
-/

namespace TCSlib.GraphTheory.Flow

section FordFulkersonAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Fuel-bounded Ford–Fulkerson augmentation loop: repeatedly searches for a simple
augmenting path over `verts` and augments along it until none exists or `fuel` is
exhausted. -/
def ffAux (N : FlowNetwork V) (verts : List V) : ℕ → NetFlow N → NetFlow N
  | 0, f => f
  | fuel + 1, f =>
    match h : findAugmentingPath N f verts with
    | none => f
    | some p =>
      ffAux N verts fuel (augmentFlow N f p (findAugmentingPath_sound N f verts h))

/-- Base equation for `ffAux` at `fuel = 0`. -/
lemma ffAux_zero (N : FlowNetwork V) (verts : List V) (f : NetFlow N) :
    ffAux N verts 0 f = f := rfl

/-- Step equation for `ffAux` when no augmenting path is found. -/
lemma ffAux_succ_none (N : FlowNetwork V) (verts : List V) (fuel : ℕ) (f : NetFlow N)
    (h : findAugmentingPath N f verts = none) :
    ffAux N verts (fuel + 1) f = f := by
  dsimp only [ffAux]
  split
  · rfl
  · rename_i p hp
    rw [h] at hp
    cases hp

/-- Step equation for `ffAux` when an augmenting path `p` is found. -/
lemma ffAux_succ_some (N : FlowNetwork V) (verts : List V) (fuel : ℕ) (f : NetFlow N)
    {p : List V} (h : findAugmentingPath N f verts = some p) :
    ffAux N verts (fuel + 1) f =
      ffAux N verts fuel (augmentFlow N f p (findAugmentingPath_sound N f verts h)) := by
  dsimp only [ffAux]
  split
  · rename_i hnone
    rw [h] at hnone
    cases hnone
  · rename_i p' hp'
    have heq : p' = p := Option.some.inj (hp'.symm.trans h)
    subst heq
    rfl

/-- `ffAux` never decreases the flow value. -/
lemma ffAux_flowValue_le (N : FlowNetwork V) (verts : List V) :
    ∀ (fuel : ℕ) (f : NetFlow N),
      flowValue N f ≤ flowValue N (ffAux N verts fuel f)
  | 0, _ => le_refl _
  | fuel + 1, f => by
    cases h : findAugmentingPath N f verts with
    | none =>
      rw [ffAux_succ_none N verts fuel f h]
    | some p =>
      rw [ffAux_succ_some N verts fuel f h]
      have hinc : flowValue N f + 1 ≤
          flowValue N (augmentFlow N f p (findAugmentingPath_sound N f verts h)) :=
        flowValue_add_one_le_augmentFlow N f p (findAugmentingPath_sound N f verts h)
      have hrec := ffAux_flowValue_le N verts fuel
        (augmentFlow N f p (findAugmentingPath_sound N f verts h))
      linarith

/-- Termination theorem for `ffAux`: whenever `verts` covers `V` and the remaining fuel
covers the gap `(outCapBound N : ℤ) - flowValue N f`, the resulting flow has no residual
path from `N.source` to `N.sink`.

**Proof sketch.**
Induct on `fuel`. At `fuel = 0`, we already have `(outCapBound N : ℤ) ≤ flowValue N f`;
any residual path would yield an augmenting path raising the value strictly above
`outCapBound N`, contradicting `flowValue_le_outCapBound`. At `fuel + 1`, either
`findAugmentingPath` returns `none` (giving non-reachability by completeness), or it
augments `f` to `f'` with `flowValue N f' ≥ flowValue N f + 1`, restoring the fuel
invariant for `fuel`. -/
theorem ffAux_not_resReach (N : FlowNetwork V) (verts : List V)
    (hverts : ∀ v : V, v ∈ verts) :
    ∀ (fuel : ℕ) (f : NetFlow N),
      (outCapBound N : ℤ) ≤ flowValue N f + (fuel : ℤ) →
      ¬ resReach N (ffAux N verts fuel f) N.source N.sink
  | 0, f, hfuel => by
    rw [ffAux_zero]
    intro hreach
    obtain ⟨p, hp⟩ := findAugmentingPath_complete N f verts hverts hreach
    have haug := findAugmentingPath_sound N f verts hp
    have hinc := flowValue_add_one_le_augmentFlow N f p haug
    have hbound := flowValue_le_outCapBound N (augmentFlow N f p haug)
    simp only [Nat.cast_zero, add_zero] at hfuel
    linarith
  | fuel + 1, f, hfuel => by
    cases h : findAugmentingPath N f verts with
    | none =>
      rw [ffAux_succ_none N verts fuel f h]
      exact not_resReach_of_findAugmentingPath_none N f verts hverts h
    | some p =>
      rw [ffAux_succ_some N verts fuel f h]
      have haug := findAugmentingPath_sound N f verts h
      have hinc := flowValue_add_one_le_augmentFlow N f p haug
      have hfuel' :
          (outCapBound N : ℤ) ≤ flowValue N (augmentFlow N f p haug) + (fuel : ℤ) := by
        push_cast at hfuel
        linarith
      exact ffAux_not_resReach N verts hverts fuel (augmentFlow N f p haug) hfuel'

/-- Executable integer Ford–Fulkerson algorithm starting from `NetFlow.zero N` with fuel
`outCapBound N`. -/
def fordFulkerson (N : FlowNetwork V) (verts : List V) : NetFlow N :=
  ffAux N verts (outCapBound N) (NetFlow.zero N)

/-- Unfolding lemma for `fordFulkerson`. -/
lemma fordFulkerson_eq (N : FlowNetwork V) (verts : List V) :
    fordFulkerson N verts = ffAux N verts (outCapBound N) (NetFlow.zero N) := rfl

/-- The flow produced by `fordFulkerson` has non-negative value. -/
lemma fordFulkerson_flowValue_nonneg (N : FlowNetwork V) (verts : List V) :
    0 ≤ flowValue N (fordFulkerson N verts) := by
  rw [fordFulkerson_eq, ← flowValue_zero N]
  exact ffAux_flowValue_le N verts (outCapBound N) (NetFlow.zero N)

/-- Over any covering vertex list `verts`, `fordFulkerson N verts` leaves no residual path
from `N.source` to `N.sink`. -/
theorem fordFulkerson_not_resReach (N : FlowNetwork V) (verts : List V)
    (hverts : ∀ v : V, v ∈ verts) :
    ¬ resReach N (fordFulkerson N verts) N.source N.sink := by
  rw [fordFulkerson_eq]
  refine ffAux_not_resReach N verts hverts (outCapBound N) (NetFlow.zero N) ?_
  rw [flowValue_zero, zero_add]

/-- Over any covering vertex list `verts`, `fordFulkerson N verts` achieves the capacity of
its reachable `s`-`t` cut. -/
theorem fordFulkerson_eq_minCut (N : FlowNetwork V) (verts : List V)
    (hverts : ∀ v : V, v ∈ verts) :
    flowValue N (fordFulkerson N verts) =
      (cutCapacity N
        (reachableCut N (fordFulkerson N verts)
          (fordFulkerson_not_resReach N verts hverts)) : ℤ) :=
  flowValue_eq_cutCapacity_of_not_resReach N (fordFulkerson N verts)
    (fordFulkerson_not_resReach N verts hverts)

/-- Over any covering vertex list `verts`, `fordFulkerson N verts` is a maximum feasible
integer flow. -/
theorem fordFulkerson_isMaxFlow (N : FlowNetwork V) (verts : List V)
    (hverts : ∀ v : V, v ∈ verts) :
    ∀ f' : NetFlow N, flowValue N f' ≤ flowValue N (fordFulkerson N verts) :=
  isMaxFlow_of_eq_cutCapacity N (fordFulkerson N verts)
    (reachableCut N (fordFulkerson N verts) (fordFulkerson_not_resReach N verts hverts))
    (fordFulkerson_eq_minCut N verts hverts)

/-- Augmenting Path Theorem: a feasible flow `f` is maximum if and only if `N.sink` is
unreachable from `N.source` in the residual graph of `(N, f)`.

**Proof sketch.**
Forward: if `N.sink` were residually reachable, choosing a covering vertex list
`Finset.univ.toList` lets `findAugmentingPath_complete` produce an augmenting path whose
augmentation strictly increases `flowValue`, contradicting maximality.
Backward: non-reachability saturates `reachableCut`, certifying maximality via weak duality. -/
theorem isMaxFlow_iff_not_resReach (N : FlowNetwork V) (f : NetFlow N) :
    (∀ f' : NetFlow N, flowValue N f' ≤ flowValue N f) ↔
      ¬ resReach N f N.source N.sink := by
  constructor
  · intro hmax hreach
    let verts : List V := Finset.univ.toList
    have hverts : ∀ v : V, v ∈ verts := fun v => Finset.mem_toList.mpr (Finset.mem_univ v)
    obtain ⟨p, hp⟩ := findAugmentingPath_complete N f verts hverts hreach
    have haug := findAugmentingPath_sound N f verts hp
    have hinc := flowValue_add_one_le_augmentFlow N f p haug
    have hle := hmax (augmentFlow N f p haug)
    linarith
  · intro hno
    exact isMaxFlow_of_eq_cutCapacity N f (reachableCut N f hno)
      (flowValue_eq_cutCapacity_of_not_resReach N f hno)

/-- Max-Flow Min-Cut Theorem (with Integrality): every integer-capacitated flow network
admits a non-negative maximum integer flow `f : NetFlow N` and a minimum `s`-`t` cut
`C : STCut N` with `flowValue N f = cutCapacity N C`.

**Proof sketch.**
Take `verts := Finset.univ.toList`, run `f := fordFulkerson N verts`, and pair it with
`C := reachableCut N f (fordFulkerson_not_resReach N verts hverts)`. Equality follows from
`fordFulkerson_eq_minCut`, and optimality of both `f` and `C` follows from weak duality. -/
theorem max_flow_eq_min_cut (N : FlowNetwork V) :
    ∃ (f : NetFlow N) (C : STCut N),
      0 ≤ flowValue N f ∧
      flowValue N f = (cutCapacity N C : ℤ) ∧
      (∀ f' : NetFlow N, flowValue N f' ≤ flowValue N f) ∧
      (∀ C' : STCut N, cutCapacity N C ≤ cutCapacity N C') := by
  let verts : List V := Finset.univ.toList
  have hverts : ∀ v : V, v ∈ verts := fun v => Finset.mem_toList.mpr (Finset.mem_univ v)
  let f : NetFlow N := fordFulkerson N verts
  let C : STCut N := reachableCut N f (fordFulkerson_not_resReach N verts hverts)
  have heq : flowValue N f = (cutCapacity N C : ℤ) := fordFulkerson_eq_minCut N verts hverts
  exact ⟨f, C,
    fordFulkerson_flowValue_nonneg N verts,
    heq,
    isMaxFlow_of_eq_cutCapacity N f C heq,
    isMinCut_of_eq_flowValue N f C heq⟩

end FordFulkersonAlgorithm

section Example

private def diamondNetwork : FlowNetwork (Fin 4) where
  cap
    | 0, 1 => 2
    | 0, 2 => 3
    | 1, 2 => 2
    | 1, 3 => 3
    | 2, 3 => 1
    | _, _ => 0
  source := 0
  sink := 3
  source_ne_sink := by decide

private lemma diamond_fordFulkerson_value :
    flowValue diamondNetwork (fordFulkerson diamondNetwork (List.finRange 4)) = 3 := by
  decide

private lemma diamond_max_flow_le_three :
    ∀ f' : NetFlow diamondNetwork, flowValue diamondNetwork f' ≤ 3 := by
  intro f'
  rw [← diamond_fordFulkerson_value]
  exact fordFulkerson_isMaxFlow diamondNetwork (List.finRange 4) List.mem_finRange f'

end Example

end TCSlib.GraphTheory.Flow
