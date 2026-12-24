/-
Copyright (c) 2026 Angela Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Angela Wu
-/

import TCSlib.GraphTheory.Kruskal
import Mathlib.Combinatorics.SimpleGraph.Acyclic

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Bridge from Kruskal's Algorithm to Mathlib `SimpleGraph`

This module connects the executable list-based implementation of Kruskal's algorithm in
`TCSlib.GraphTheory.Kruskal` to Mathlib's `SimpleGraph` API. In addition to transporting
subgraph containment, connectivity preservation, and weight optimality, we prove that
Kruskal's output graph is acyclic (`SimpleGraph.IsAcyclic`), yielding a minimum spanning
forest in general and a minimum spanning tree (`SimpleGraph.IsTree`) whenever the input
graph is connected.

## Main definitions

- `TCSlib.GraphTheory.Bridge.toSimpleGraph`: the `SimpleGraph (Fin n)` induced by a list of
  weighted edges `List (Kruskal.WEdge n)`.

## Main results

- `TCSlib.GraphTheory.Bridge.toSimpleGraph_reachable_iff`: reachability in `toSimpleGraph edges`
  coincides with `Kruskal.Reach edges`.
- `TCSlib.GraphTheory.Bridge.kruskal_le`: `toSimpleGraph (Kruskal.kruskal n E)` is a subgraph
  of `toSimpleGraph E`.
- `TCSlib.GraphTheory.Bridge.kruskal_reachable_iff`: Kruskal's output preserves all
  connected components of `toSimpleGraph E`.
- `TCSlib.GraphTheory.Bridge.kruskal_isAcyclic`: Kruskal's output graph is acyclic
  (a spanning forest).
- `TCSlib.GraphTheory.Bridge.kruskal_isTree`: if `toSimpleGraph E` is connected, then
  `toSimpleGraph (Kruskal.kruskal n E)` is a tree (`SimpleGraph.IsTree`).
- `TCSlib.GraphTheory.Bridge.kruskal_optimal_simpleGraph`: Kruskal's output achieves minimum
  total weight among all spanning edge subsets of `E` in the `SimpleGraph.Reachable` sense.

## References

- [Kru56] J. B. Kruskal, *On the shortest spanning subtree of a graph and the traveling
  salesman problem*, Proc. Amer. Math. Soc. 7 (1956), 48–50.
- [CLRS22] T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein,
  *Introduction to Algorithms*, 4th ed., MIT Press, 2022, Chapter 21.
-/

namespace TCSlib.GraphTheory.Bridge

open Kruskal

/-- The `SimpleGraph` on `Fin n` whose edges are the non-loop undirected edges present in
`edges`. -/
def toSimpleGraph {n : ℕ} (edges : List (WEdge n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (Kruskal.SymAdj edges)

/-- Adjacency in `toSimpleGraph edges` is equivalent to distinctness of endpoints together
with symmetric edge membership `Kruskal.SymAdj`. -/
lemma toSimpleGraph_adj {n : ℕ} {edges : List (WEdge n)} {u v : Fin n} :
    (toSimpleGraph edges).Adj u v ↔ u ≠ v ∧ Kruskal.SymAdj edges u v := by
  unfold toSimpleGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, Kruskal.symAdj_symm h⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

/-- The empty edge list induces the edgeless graph `⊥`. -/
lemma toSimpleGraph_nil {n : ℕ} :
    toSimpleGraph ([] : List (WEdge n)) = ⊥ := by
  ext u v
  simp only [toSimpleGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
  intro _ ⟨e, he, _⟩
  cases he

/-- `toSimpleGraph` is monotone with respect to edge membership. -/
lemma toSimpleGraph_mono {n : ℕ} {e₁ e₂ : List (WEdge n)} (h : ∀ e ∈ e₁, e ∈ e₂) :
    toSimpleGraph e₁ ≤ toSimpleGraph e₂ := by
  intro u v huv
  rw [toSimpleGraph_adj] at huv ⊢
  exact ⟨huv.1, Kruskal.symAdj_mono huv.2 h⟩

/-- Two edge lists with the same elements induce the same `SimpleGraph`. -/
lemma toSimpleGraph_congr_mem {n : ℕ} {e₁ e₂ : List (WEdge n)} (h : ∀ e, e ∈ e₁ ↔ e ∈ e₂) :
    toSimpleGraph e₁ = toSimpleGraph e₂ :=
  le_antisymm (toSimpleGraph_mono fun e he => (h e).mp he)
    (toSimpleGraph_mono fun e he => (h e).mpr he)

/-- Prepending an edge corresponds to taking the supremum with that single edge.

**Proof sketch.**
Compare adjacency directly on both sides by case splitting on whether the witnessing edge
in `e :: rest` is the head `e` or belongs to `rest`. -/
lemma toSimpleGraph_cons_eq_sup {n : ℕ} (e : WEdge n) (rest : List (WEdge n)) :
    toSimpleGraph (e :: rest) =
      toSimpleGraph rest ⊔ SimpleGraph.fromEdgeSet ({s(e.u, e.v)} : Set (Sym2 (Fin n))) := by
  ext u v
  simp only [toSimpleGraph_adj, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
  constructor
  · rintro ⟨hne, ⟨g, hg, hgv⟩⟩
    rcases List.mem_cons.mp hg with rfl | hmem
    · right
      refine ⟨?_, hne⟩
      rcases hgv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · left
      exact ⟨hne, ⟨g, hmem, hgv⟩⟩
  · rintro (⟨hne, hsym⟩ | ⟨hpair, hne⟩)
    · exact ⟨hne, Kruskal.symAdj_mono hsym fun _ hx => List.mem_cons_of_mem _ hx⟩
    · refine ⟨hne, ⟨e, List.mem_cons_self .., ?_⟩⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩

/-- Reachability in `toSimpleGraph edges` coincides with `Kruskal.Reach edges`.

**Proof sketch.**
Forward: induct on a `SimpleGraph.Walk`, lifting each adjacency to a single `SymAdj` step.
Backward: induct on `Relation.ReflTransGen`, collapsing self-loops to reflexivity and
lifting non-loop `SymAdj` steps to edges of `toSimpleGraph edges`. -/
lemma toSimpleGraph_reachable_iff {n : ℕ} (edges : List (WEdge n)) (u v : Fin n) :
    (toSimpleGraph edges).Reachable u v ↔ Kruskal.Reach edges u v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | @cons x y z hxy _ ih =>
      have hsym : Kruskal.SymAdj edges x y := (toSimpleGraph_adj.mp hxy).2
      exact Relation.ReflTransGen.head hsym ih
  · intro h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail y z _ hyz ih =>
      by_cases heq : y = z
      · subst heq; exact ih
      · have hadj : (toSimpleGraph edges).Adj y z := toSimpleGraph_adj.mpr ⟨heq, hyz⟩
        exact ih.trans hadj.reachable

/-- Decomposing reachability after adding a single undirected edge `s(u, v)` to a graph `H`.

**Proof sketch.**
Induct on a walk `p` in `H ⊔ fromEdgeSet {s(u, v)}`. Steps in `H` extend the first endpoint
in whichever branch the tail walk satisfies; steps across `s(u, v)` either anchor one side
at `u` or `v`, or cancel a second crossing of `s(u, v)` back into a walk inside `H`. -/
lemma reachable_sup_single_edge {V : Type*} {H : SimpleGraph V} {u v a b : V}
    (h : (H ⊔ SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 V))).Reachable a b) :
    H.Reachable a b ∨ (H.Reachable a u ∧ H.Reachable v b) ∨ (H.Reachable a v ∧ H.Reachable u b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons x y z hxy _ ih =>
    simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
      Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hxy
    rcases hxy with hH | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
    · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (hH.reachable.trans h1)
      · exact Or.inr (Or.inl ⟨hH.reachable.trans h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hH.reachable.trans h1, h2⟩)
    · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h1⟩)
      · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
      · exact Or.inl h2
    · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h1⟩)
      · exact Or.inl h2
      · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)

/-- Adding an edge whose endpoints are not already reachable preserves acyclicity.

**Proof sketch.**
By `SimpleGraph.isAcyclic_iff_forall_edge_isBridge`, it suffices to show every edge `s(a, b)`
of `toSimpleGraph (e :: rest)` is a bridge. If `s(a, b) = s(e.u, e.v)`, deleting it leaves a
subgraph of `toSimpleGraph rest`, where `e.u` and `e.v` are unreachable by hypothesis.
Otherwise `s(a, b)` is already a bridge of `toSimpleGraph rest`; applying
`reachable_sup_single_edge` to a hypothetical bypass walk in `H ⊔ {s(e.u, e.v)}` shows that
any bypass would connect `e.u` and `e.v` inside `toSimpleGraph rest`, contradicting `hnot`. -/
lemma isAcyclic_cons_of_not_reach {n : ℕ} {e : WEdge n} {rest : List (WEdge n)}
    (hacyc : (toSimpleGraph rest).IsAcyclic)
    (hnot : ¬ Kruskal.Reach rest e.u e.v) :
    (toSimpleGraph (e :: rest)).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_edge_isBridge] at hacyc ⊢
  intro x hx
  induction x using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at hx
    rw [SimpleGraph.isBridge_iff]
    refine ⟨hx, fun hreach => ?_⟩
    by_cases heq : s(a, b) = s(e.u, e.v)
    · have hsub :
          toSimpleGraph (e :: rest) \ SimpleGraph.fromEdgeSet ({s(a, b)} : Set (Sym2 (Fin n))) ≤
            toSimpleGraph rest := by
        intro p q hpq
        rw [SimpleGraph.sdiff_adj, toSimpleGraph_cons_eq_sup, SimpleGraph.sup_adj] at hpq
        rcases hpq.1 with hrest | he_adj
        · exact hrest
        · exfalso
          apply hpq.2
          rw [heq]
          exact he_adj
      have hreach_rest : (toSimpleGraph rest).Reachable a b :=
        SimpleGraph.Reachable.mono hsub hreach
      rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot ((toSimpleGraph_reachable_iff rest e.u e.v).mp hreach_rest)
      · exact hnot ((toSimpleGraph_reachable_iff rest e.u e.v).mp hreach_rest.symm)
    · have hadj_rest : (toSimpleGraph rest).Adj a b := by
        rw [toSimpleGraph_cons_eq_sup, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
          Set.mem_singleton_iff] at hx
        rcases hx with h | ⟨hpair, _⟩
        · exact h
        · exact absurd hpair heq
      have hbridge :
          ¬ (toSimpleGraph rest \ SimpleGraph.fromEdgeSet ({s(a, b)} : Set (Sym2 (Fin n)))).Reachable
              a b :=
        (SimpleGraph.isBridge_iff.mp (hacyc (by rw [SimpleGraph.mem_edgeSet]; exact hadj_rest))).2
      let H : SimpleGraph (Fin n) :=
        toSimpleGraph rest \ SimpleGraph.fromEdgeSet ({s(a, b)} : Set (Sym2 (Fin n)))
      have hsub_sup :
          toSimpleGraph (e :: rest) \ SimpleGraph.fromEdgeSet ({s(a, b)} : Set (Sym2 (Fin n))) ≤
            H ⊔ SimpleGraph.fromEdgeSet ({s(e.u, e.v)} : Set (Sym2 (Fin n))) := by
        intro p q hpq
        rw [SimpleGraph.sdiff_adj, toSimpleGraph_cons_eq_sup, SimpleGraph.sup_adj] at hpq
        rw [SimpleGraph.sup_adj]
        rcases hpq.1 with hrest | he_adj
        · exact Or.inl ⟨hrest, hpq.2⟩
        · exact Or.inr he_adj
      have hH_le : H ≤ toSimpleGraph rest := fun _ _ h => h.1
      have hdecomp := reachable_sup_single_edge (SimpleGraph.Reachable.mono hsub_sup hreach)
      rcases hdecomp with hHab | ⟨hHau, hHvb⟩ | ⟨hHav, hHub⟩
      · exact hbridge hHab
      · have h1 : (toSimpleGraph rest).Reachable e.u a :=
          (SimpleGraph.Reachable.mono hH_le hHau).symm
        have h2 : (toSimpleGraph rest).Reachable b e.v :=
          (SimpleGraph.Reachable.mono hH_le hHvb).symm
        exact hnot ((toSimpleGraph_reachable_iff rest e.u e.v).mp
          (h1.trans (hadj_rest.reachable.trans h2)))
      · have h1 : (toSimpleGraph rest).Reachable e.u b :=
          SimpleGraph.Reachable.mono hH_le hHub
        have h2 : (toSimpleGraph rest).Reachable a e.v :=
          SimpleGraph.Reachable.mono hH_le hHav
        exact hnot ((toSimpleGraph_reachable_iff rest e.u e.v).mp
          (h1.trans (hadj_rest.symm.reachable.trans h2)))

/-- `Kruskal.processEdges` preserves acyclicity whenever the union-find state matches
reachability in the accumulator `acc`.

**Proof sketch.**
Induct on `edges` generalizing `uf` and `acc`. When `edges = []`, the output is `acc.reverse`,
whose induced graph equals `toSimpleGraph acc`. When `e` is accepted, `uf.find e.u ≠ uf.find e.v`
implies `¬ Kruskal.Reach acc e.u e.v`, so `isAcyclic_cons_of_not_reach` preserves acyclicity
and `Kruskal.mergeAll_iff_reach` updates the union-find invariant for `e :: acc`. -/
lemma processEdges_isAcyclic {n : ℕ} (edges : List (WEdge n)) (uf : UF n)
    (acc : List (WEdge n))
    (huf : ∀ a b : Fin n, uf a = uf b ↔ Kruskal.Reach acc a b)
    (hacyc : (toSimpleGraph acc).IsAcyclic) :
    (toSimpleGraph (Kruskal.processEdges edges uf acc)).IsAcyclic := by
  induction edges generalizing uf acc with
  | nil =>
    simp only [Kruskal.processEdges]
    have hrev : toSimpleGraph acc.reverse = toSimpleGraph acc :=
      toSimpleGraph_congr_mem fun e => List.mem_reverse
    rw [hrev]
    exact hacyc
  | cons e rest ih =>
    simp only [Kruskal.processEdges]
    split_ifs with hne
    · have hnot : ¬ Kruskal.Reach acc e.u e.v := fun hr => hne ((huf e.u e.v).mpr hr)
      have hacyc' : (toSimpleGraph (e :: acc)).IsAcyclic :=
        isAcyclic_cons_of_not_reach hacyc hnot
      have huf' : ∀ a b : Fin n, (uf.merge e.u e.v) a = (uf.merge e.u e.v) b ↔
          Kruskal.Reach (e :: acc) a b := by
        intro a b
        have hmerge := Kruskal.mergeAll_iff_reach uf acc [e] huf a b
        simp only [UF.mergeAll] at hmerge
        rw [hmerge]
        exact Kruskal.reach_mem_iff fun x => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          exact or_comm
      exact ih (uf.merge e.u e.v) (e :: acc) huf' hacyc'
    · exact ih uf acc huf hacyc

/-- Kruskal's output induces a subgraph of the input edge list. -/
theorem kruskal_le {n : ℕ} (E : List (WEdge n)) :
    toSimpleGraph (Kruskal.kruskal n E) ≤ toSimpleGraph E :=
  toSimpleGraph_mono (Kruskal.kruskal_subset E)

/-- Kruskal's output preserves reachability (and hence all connected components) of the
input graph. -/
theorem kruskal_reachable_iff {n : ℕ} (E : List (WEdge n)) (u v : Fin n) :
    (toSimpleGraph (Kruskal.kruskal n E)).Reachable u v ↔ (toSimpleGraph E).Reachable u v := by
  rw [toSimpleGraph_reachable_iff, toSimpleGraph_reachable_iff]
  exact ⟨fun h => Kruskal.reach_mono h (Kruskal.kruskal_subset E),
    Kruskal.kruskal_spans E u v⟩

/-- Kruskal's output graph is acyclic (a spanning forest of `toSimpleGraph E`).

**Proof sketch.**
Apply `processEdges_isAcyclic` to the sorted edge list starting from `UF.init n` and `[]`.
The empty list induces `⊥`, which has no cycles because every cycle has positive length. -/
theorem kruskal_isAcyclic {n : ℕ} (E : List (WEdge n)) :
    (toSimpleGraph (Kruskal.kruskal n E)).IsAcyclic := by
  unfold Kruskal.kruskal
  refine processEdges_isAcyclic _ (UF.init n) [] ?_ ?_
  · intro a b
    simpa [UF.mergeAll] using Kruskal.mergeAll_init_iff ([] : List (WEdge n)) a b
  · rw [toSimpleGraph_nil]
    intro v c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons hadj _ => exact (SimpleGraph.bot_adj _ _).mp hadj

/-- If the input graph `toSimpleGraph E` is connected, then Kruskal's algorithm outputs a
spanning tree (`SimpleGraph.IsTree`). -/
theorem kruskal_isTree {n : ℕ} (E : List (WEdge n))
    (hconn : (toSimpleGraph E).Connected) :
    (toSimpleGraph (Kruskal.kruskal n E)).IsTree := by
  haveI : Nonempty (Fin n) := hconn.nonempty
  refine ⟨?_, kruskal_isAcyclic E⟩
  refine ⟨fun u v => (kruskal_reachable_iff E u v).mpr (hconn u v)⟩

/-- Kruskal's output achieves minimum total weight among all subsets `S` of `E` that span the
same reachability relation in `SimpleGraph`. -/
theorem kruskal_optimal_simpleGraph {n : ℕ} (E S : List (WEdge n))
    (hSsub : ∀ e ∈ S, e ∈ E)
    (hSspan : ∀ u v : Fin n, (toSimpleGraph E).Reachable u v → (toSimpleGraph S).Reachable u v) :
    Kruskal.totalWeight (Kruskal.kruskal n E) ≤ Kruskal.totalWeight S := by
  refine Kruskal.kruskal_optimal E S hSsub fun u v h => ?_
  exact (toSimpleGraph_reachable_iff S u v).mp
    (hSspan u v ((toSimpleGraph_reachable_iff E u v).mpr h))

section Example

private def triangleEdges : List (WEdge 3) :=
  [⟨0, 1, 3⟩, ⟨1, 2, 1⟩, ⟨0, 2, 2⟩]

/-- **Proof sketch.** Witness the spanning pair `{1,2}` and `{0,2}` of total weight 3 and apply
`kruskal_optimal_simpleGraph`. -/
private lemma triangle_kruskal_weight_le :
    Kruskal.totalWeight (Kruskal.kruskal 3 triangleEdges) ≤ 3 := by
  let S : List (WEdge 3) := [⟨1, 2, 1⟩, ⟨0, 2, 2⟩]
  have hSsub : ∀ e ∈ S, e ∈ triangleEdges := by
    intro e he
    simp only [S, triangleEdges, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hSspan : ∀ u v : Fin 3,
      (toSimpleGraph triangleEdges).Reachable u v → (toSimpleGraph S).Reachable u v := by
    intro u v _
    have h12 : (toSimpleGraph S).Adj 1 2 :=
      toSimpleGraph_adj.mpr ⟨by decide, ⟨⟨1, 2, 1⟩, by decide, Or.inl ⟨rfl, rfl⟩⟩⟩
    have h02 : (toSimpleGraph S).Adj 0 2 :=
      toSimpleGraph_adj.mpr ⟨by decide, ⟨⟨0, 2, 2⟩, by decide, Or.inl ⟨rfl, rfl⟩⟩⟩
    have h2_all : ∀ w : Fin 3, (toSimpleGraph S).Reachable 2 w := by
      intro w
      fin_cases w
      · exact h02.symm.reachable
      · exact h12.symm.reachable
      · exact SimpleGraph.Reachable.refl _
    exact (h2_all u).symm.trans (h2_all v)
  calc
    Kruskal.totalWeight (Kruskal.kruskal 3 triangleEdges) ≤ Kruskal.totalWeight S :=
      kruskal_optimal_simpleGraph triangleEdges S hSsub hSspan
    _ = 3 := by decide

private lemma triangle_kruskal_isTree :
    (toSimpleGraph (Kruskal.kruskal 3 triangleEdges)).IsTree := by
  refine kruskal_isTree triangleEdges ⟨fun u v => ?_⟩
  have h01 : (toSimpleGraph triangleEdges).Adj 0 1 :=
    toSimpleGraph_adj.mpr ⟨by decide, ⟨⟨0, 1, 3⟩, by decide, Or.inl ⟨rfl, rfl⟩⟩⟩
  have h12 : (toSimpleGraph triangleEdges).Adj 1 2 :=
    toSimpleGraph_adj.mpr ⟨by decide, ⟨⟨1, 2, 1⟩, by decide, Or.inl ⟨rfl, rfl⟩⟩⟩
  have h0_all : ∀ w : Fin 3, (toSimpleGraph triangleEdges).Reachable 0 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  exact (h0_all u).symm.trans (h0_all v)

end Example

end TCSlib.GraphTheory.Bridge
