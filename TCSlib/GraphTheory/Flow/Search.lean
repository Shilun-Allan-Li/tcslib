/-
Copyright (c) 2026 Angela Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Angela Wu
-/

import TCSlib.GraphTheory.Flow.Residual

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Computable Simple Augmenting Path Search

This module implements a `Classical`-free, computable breadth-first search (`bfsWave` /
`bfsLayers`) for finding a simple (`List.Nodup`) augmenting path from `N.source` to
`N.sink` in the residual graph of `(N, f)`. We prove both soundness (any returned path
satisfies `IsAugmentingPath N f p`) and completeness (whenever `N.sink` is reachable from
`N.source` in the residual graph and `verts` covers `V`, the search returns `some p`).

## Main definitions

- `TCSlib.GraphTheory.Flow.lookupPath`: association-list lookup for a vertex's stored
  reverse path.
- `TCSlib.GraphTheory.Flow.bfsWave`: one breadth-first expansion wave over a vertex list.
- `TCSlib.GraphTheory.Flow.bfsLayers`: `k`-step iterated breadth-first expansion from a
  source vertex.
- `TCSlib.GraphTheory.Flow.ValidReached`: structural invariant maintained across BFS waves
  (endpoints, `Nodup`, closure under membership, and residual adjacency).
- `TCSlib.GraphTheory.Flow.findAugmentingPath`: computable simple augmenting path finder.

## Main results

- `TCSlib.GraphTheory.Flow.findAugmentingPath_sound`: any path returned by
  `findAugmentingPath` satisfies `IsAugmentingPath N f p`.
- `TCSlib.GraphTheory.Flow.findAugmentingPath_complete`: if `verts` covers `V` and
  `resReach N f N.source N.sink`, then `findAugmentingPath` succeeds.
- `TCSlib.GraphTheory.Flow.not_resReach_of_findAugmentingPath_none`: if
  `findAugmentingPath` returns `none` over a covering vertex list, then `N.sink` is
  unreachable from `N.source` in the residual graph.

## References

- [FF56] L. R. Ford and D. R. Fulkerson, *Maximal flow through a network*,
  Canadian Journal of Mathematics 8 (1956), 399–404.
- [CLRS22] T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein,
  *Introduction to Algorithms*, 4th ed., MIT Press, 2022, Chapters 20 and 24.
-/

namespace TCSlib.GraphTheory.Flow

section PathAppendHelper

variable {V : Type*}

/-- Appending a single vertex `v` to a non-empty path ending at `u` appends the arc `(u, v)`
to `pathArcs`. -/
lemma pathArcs_append_singleton {l : List V} {u v : V} (hlast : l.getLast? = some u) :
    pathArcs (l ++ [v]) = pathArcs l ++ [(u, v)] := by
  induction l with
  | nil => simp at hlast
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      rfl
    | cons b rest =>
      have hlast' : (b :: rest).getLast? = some u := by
        simpa [List.getLast?_cons_cons] using hlast
      change (a, b) :: pathArcs ((b :: rest) ++ [v]) = (a, b) :: (pathArcs (b :: rest) ++ [(u, v)])
      rw [ih hlast']

end PathAppendHelper

section ComputableBFS

variable {V : Type*} [DecidableEq V]

/-- Look up the stored reverse path for vertex `v` in an association list `reached`. -/
def lookupPath (reached : List (V × List V)) (v : V) : Option (List V) :=
  (reached.find? fun kv => decide (kv.1 = v)).map Prod.snd

/-- Unfolding lemma for `lookupPath`. -/
lemma lookupPath_eq (reached : List (V × List V)) (v : V) :
    lookupPath reached v = (reached.find? fun kv => decide (kv.1 = v)).map Prod.snd := rfl

/-- If `lookupPath reached v = some p`, then `(v, p) ∈ reached`. -/
lemma mem_of_lookupPath_eq_some {reached : List (V × List V)} {v : V} {p : List V}
    (h : lookupPath reached v = some p) :
    (v, p) ∈ reached := by
  rw [lookupPath_eq, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨v', p'⟩, hfind, hp⟩
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  simp only [decide_eq_true_eq] at hpred
  dsimp only at hp
  subst hpred; subst hp
  exact hmem

/-- `lookupPath reached v` is `some` if and only if some entry for `v` belongs to
`reached`. -/
lemma lookupPath_isSome_iff (reached : List (V × List V)) (v : V) :
    (lookupPath reached v).isSome ↔ ∃ p, (v, p) ∈ reached := by
  constructor
  · intro h
    cases hval : lookupPath reached v with
    | none => simp [hval] at h
    | some p => exact ⟨p, mem_of_lookupPath_eq_some hval⟩
  · rintro ⟨p, hp⟩
    rw [lookupPath_eq, Option.isSome_map]
    cases hfind : reached.find? (fun kv => decide (kv.1 = v)) with
    | none =>
      have h := List.find?_eq_none.mp hfind (v, p) hp
      simp at h
    | some _ => rfl

/-- One breadth-first expansion wave: append `(v, v :: p)` for every unreached vertex
`v ∈ verts` adjacent from some already-reached `(u, p) ∈ reached`. -/
def bfsWave (adj : V → V → Bool) (verts : List V) (reached : List (V × List V)) :
    List (V × List V) :=
  reached ++ verts.filterMap fun v =>
    if (lookupPath reached v).isSome then none
    else
      match reached.find? (fun kv => adj kv.1 v) with
      | some (_, p) => some (v, v :: p)
      | none => none

/-- Unfolding lemma for `bfsWave`. -/
lemma bfsWave_eq (adj : V → V → Bool) (verts : List V) (reached : List (V × List V)) :
    bfsWave adj verts reached =
      reached ++ verts.filterMap (fun v =>
        if (lookupPath reached v).isSome then none
        else
          match reached.find? (fun kv => adj kv.1 v) with
          | some (_, p) => some (v, v :: p)
          | none => none) := rfl

/-- Every entry already in `reached` remains in `bfsWave adj verts reached`. -/
lemma mem_bfsWave_of_mem (adj : V → V → Bool) (verts : List V)
    {reached : List (V × List V)} {kv : V × List V} (h : kv ∈ reached) :
    kv ∈ bfsWave adj verts reached :=
  List.mem_append_left _ h

/-- Iterated `k`-layer breadth-first search starting from `[(s, [s])]`. -/
def bfsLayers (adj : V → V → Bool) (verts : List V) (s : V) : ℕ → List (V × List V)
  | 0 => [(s, [s])]
  | k + 1 => bfsWave adj verts (bfsLayers adj verts s k)

/-- Base case of `bfsLayers`. -/
lemma bfsLayers_zero (adj : V → V → Bool) (verts : List V) (s : V) :
    bfsLayers adj verts s 0 = [(s, [s])] := rfl

/-- Step recurrence of `bfsLayers`. -/
lemma bfsLayers_succ (adj : V → V → Bool) (verts : List V) (s : V) (k : ℕ) :
    bfsLayers adj verts s (k + 1) = bfsWave adj verts (bfsLayers adj verts s k) := rfl

/-- Monotonicity of `bfsLayers` in the layer index. -/
lemma mem_bfsLayers_mono (adj : V → V → Bool) (verts : List V) (s : V)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {kv : V × List V} (h : kv ∈ bfsLayers adj verts s k₁) :
    kv ∈ bfsLayers adj verts s k₂ := by
  induction hle with
  | refl => exact h
  | step _ ih => exact mem_bfsWave_of_mem adj verts ih

/-- Structural invariant on the list of reached `(vertex, reversedPath)` pairs during BFS. -/
structure ValidReached (adj : V → V → Bool) (s : V) (reached : List (V × List V)) : Prop where
  /-- Each stored reverse path begins at its key vertex `v`. -/
  head_eq : ∀ v p, (v, p) ∈ reached → p.head? = some v
  /-- Each stored reverse path ends at the source `s`. -/
  last_eq : ∀ v p, (v, p) ∈ reached → p.getLast? = some s
  /-- Each stored reverse path has no repeated vertices. -/
  nodup : ∀ v p, (v, p) ∈ reached → p.Nodup
  /-- Every vertex appearing on any stored path is itself reached. -/
  closed : ∀ v p, (v, p) ∈ reached → ∀ x ∈ p, ∃ q, (x, q) ∈ reached
  /-- Reversing any stored path yields valid `adj`-arcs from `s` to `v`. -/
  arcs_adj : ∀ v p, (v, p) ∈ reached → ∀ e ∈ pathArcs p.reverse, adj e.1 e.2 = true

omit [DecidableEq V] in
/-- The initial singleton frontier `[(s, [s])]` satisfies `ValidReached`.

**Proof sketch.**
The only element of `[(s, [s])]` is `(s, [s])`, whose head and last element are both `s`,
which is trivially `Nodup`, closed, and has no arcs. -/
lemma validReached_init (adj : V → V → Bool) (s : V) :
    ValidReached adj s [(s, [s])] where
  head_eq := by
    intro v p h
    rw [List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  last_eq := by
    intro v p h
    rw [List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  nodup := by
    intro v p h
    rw [List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact List.nodup_singleton v
  closed := by
    intro v p h x hx
    rw [List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨[x], List.mem_singleton_self _⟩
  arcs_adj := by
    intro v p h e he
    rw [List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [pathArcs_singleton] at he

/-- Helper extracting the predecessor witness for every newly added entry in `bfsWave`.

**Proof sketch.**
Unpack `List.mem_filterMap` on the appended list. The `if` guard forces
`(lookupPath reached v).isSome = false`, and matching `reached.find?` yields `(u, p)` in
`reached` with `adj u v = true` and `q = v :: p`. -/
lemma mem_bfsWave_cases (adj : V → V → Bool) (verts : List V)
    {reached : List (V × List V)} {v : V} {q : List V}
    (h : (v, q) ∈ bfsWave adj verts reached) :
    (v, q) ∈ reached ∨
      ((∀ r, (v, r) ∉ reached) ∧
        ∃ u p, (u, p) ∈ reached ∧ adj u v = true ∧ q = v :: p) := by
  rw [bfsWave_eq, List.mem_append] at h
  rcases h with hold | hnew
  · exact Or.inl hold
  · right
    rw [List.mem_filterMap] at hnew
    rcases hnew with ⟨v', _, hopt⟩
    split_ifs at hopt with hseen
    cases hfind : reached.find? (fun kv => adj kv.1 v') with
    | none => simp [hfind] at hopt
    | some kv =>
      rcases kv with ⟨u, p⟩
      simp only [hfind, Option.some.injEq, Prod.mk.injEq] at hopt
      rcases hopt with ⟨rfl, rfl⟩
      have hnot : ∀ r, (v', r) ∉ reached := by
        intro r hr
        exact hseen ((lookupPath_isSome_iff reached v').mpr ⟨r, hr⟩)
      have humem : (u, p) ∈ reached := List.mem_of_find?_eq_some hfind
      have huadj : adj u v' = true := by simpa using List.find?_some hfind
      exact ⟨hnot, u, p, humem, huadj, rfl⟩

/-- `bfsWave` preserves `ValidReached`.

**Proof sketch.**
By `mem_bfsWave_cases`, each pair `(v, q)` in `bfsWave adj verts reached` is either already
in `reached` (inherited directly) or of the form `(v, v :: p)` with `(u, p) ∈ reached`,
`adj u v = true`, and no entry for `v` in `reached`. The absence of `v` in `reached` combined
with `hval.closed` immediately gives `v ∉ p`, establishing `(v :: p).Nodup`; reversing
`v :: p` appends `(u, v)` to `pathArcs p.reverse` via `pathArcs_append_singleton`. -/
lemma validReached_bfsWave (adj : V → V → Bool) (verts : List V) (s : V)
    {reached : List (V × List V)} (hval : ValidReached adj s reached) :
    ValidReached adj s (bfsWave adj verts reached) where
  head_eq := by
    intro v q hq
    rcases mem_bfsWave_cases adj verts hq with hold | ⟨_, u, p, _, _, rfl⟩
    · exact hval.head_eq v q hold
    · rfl
  last_eq := by
    intro v q hq
    rcases mem_bfsWave_cases adj verts hq with hold | ⟨_, u, p, humem, _, rfl⟩
    · exact hval.last_eq v q hold
    · cases p with
      | nil =>
        have hh := hval.head_eq u [] humem
        simp at hh
      | cons a tl =>
        simpa [List.getLast?_cons_cons] using hval.last_eq u (a :: tl) humem
  nodup := by
    intro v q hq
    rcases mem_bfsWave_cases adj verts hq with hold | ⟨hnot, u, p, humem, _, rfl⟩
    · exact hval.nodup v q hold
    · rw [List.nodup_cons]
      refine ⟨fun hvmem => ?_, hval.nodup u p humem⟩
      obtain ⟨r, hr⟩ := hval.closed u p humem v hvmem
      exact hnot r hr
  closed := by
    intro v q hq x hx
    rcases mem_bfsWave_cases adj verts hq with hold | ⟨_, u, p, humem, _, rfl⟩
    · obtain ⟨r, hr⟩ := hval.closed v q hold x hx
      exact ⟨r, mem_bfsWave_of_mem adj verts hr⟩
    · rw [List.mem_cons] at hx
      rcases hx with rfl | hxp
      · exact ⟨x :: p, hq⟩
      · obtain ⟨r, hr⟩ := hval.closed u p humem x hxp
        exact ⟨r, mem_bfsWave_of_mem adj verts hr⟩
  arcs_adj := by
    intro v q hq e he
    rcases mem_bfsWave_cases adj verts hq with hold | ⟨_, u, p, humem, huadj, rfl⟩
    · exact hval.arcs_adj v q hold e he
    · rw [List.reverse_cons] at he
      have hlast : p.reverse.getLast? = some u := by
        rw [List.getLast?_reverse]
        exact hval.head_eq u p humem
      rw [pathArcs_append_singleton hlast, List.mem_append, List.mem_singleton] at he
      rcases he with hold_arc | rfl
      · exact hval.arcs_adj u p humem e hold_arc
      · exact huadj

/-- Every layer of `bfsLayers` satisfies `ValidReached`. -/
lemma validReached_bfsLayers (adj : V → V → Bool) (verts : List V) (s : V) (k : ℕ) :
    ValidReached adj s (bfsLayers adj verts s k) := by
  induction k with
  | zero => exact validReached_init adj s
  | succ k ih => exact validReached_bfsWave adj verts s ih

/-- One-step expansion completeness: if `u` is reached, `adj u v = true`, and `v ∈ verts`,
then `v` is reached after one `bfsWave`. -/
lemma bfsWave_step (adj : V → V → Bool) (verts : List V)
    {reached : List (V × List V)} {u v : V} {p : List V}
    (hu : (u, p) ∈ reached) (huv : adj u v = true) (hv : v ∈ verts) :
    ∃ q, (v, q) ∈ bfsWave adj verts reached := by
  by_cases hseen : (lookupPath reached v).isSome
  · obtain ⟨q, hq⟩ := (lookupPath_isSome_iff reached v).mp hseen
    exact ⟨q, mem_bfsWave_of_mem adj verts hq⟩
  · cases hfind : reached.find? (fun kv => adj kv.1 v) with
    | none =>
      have h := List.find?_eq_none.mp hfind (u, p) hu
      exact absurd huv h
    | some kv =>
      rcases kv with ⟨u', p'⟩
      refine ⟨v :: p', ?_⟩
      rw [bfsWave_eq]
      apply List.mem_append_right
      rw [List.mem_filterMap]
      exact ⟨v, hv, by simp [hseen, hfind]⟩

/-- Completeness of `bfsLayers` after `Fintype.card V` layers: every vertex reachable from
`s` along `adj` is discovered whenever `verts` covers `V`.

**Proof sketch.**
Let `S k` be the finite set of vertices discovered by layer `k`. Since `S 0` contains `s`
and `S k ⊆ S (k + 1) ⊆ Finset.univ`, there must exist `k < Fintype.card V` with
`S k = S (k + 1)` (otherwise cardinalities would exceed `Fintype.card V`). At that fixed
point `S k` is closed under `adj` via `bfsWave_step`, so induction on
`Relation.ReflTransGen` places every reachable `t` in `S k ⊆ S (Fintype.card V)`. -/
lemma bfsLayers_complete [Fintype V] (adj : V → V → Bool) (verts : List V)
    (hverts : ∀ v : V, v ∈ verts) (s t : V)
    (hreach : Relation.ReflTransGen (fun u v => adj u v = true) s t) :
    ∃ p, (t, p) ∈ bfsLayers adj verts s verts.length := by
  let S : ℕ → Finset V := fun k =>
    Finset.univ.filter fun v => (lookupPath (bfsLayers adj verts s k) v).isSome
  have hmemS : ∀ k v, v ∈ S k ↔ ∃ p, (v, p) ∈ bfsLayers adj verts s k := by
    intro k v
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, lookupPath_isSome_iff]
  have hmono : ∀ k, S k ⊆ S (k + 1) := by
    intro k v hv
    rw [hmemS] at hv ⊢
    obtain ⟨p, hp⟩ := hv
    exact ⟨p, mem_bfsWave_of_mem adj verts hp⟩
  have hcard_le : Fintype.card V ≤ verts.length := by
    have hsub : (Finset.univ : Finset V) ⊆ verts.toFinset := by
      intro v _
      exact List.mem_toFinset.mpr (hverts v)
    calc
      Fintype.card V = (Finset.univ : Finset V).card := rfl
      _ ≤ verts.toFinset.card := Finset.card_le_card hsub
      _ ≤ verts.length := List.toFinset_card_le verts
  have hfix : ∃ k ≤ Fintype.card V, S k = S (k + 1) := by
    by_contra hno
    push_neg at hno
    have hgrow : ∀ k ≤ Fintype.card V, k + 1 ≤ (S k).card := by
      intro k hk
      induction k with
      | zero =>
        have hs0 : s ∈ S 0 := (hmemS 0 s).mpr ⟨[s], List.mem_singleton_self _⟩
        exact Finset.card_pos.mpr ⟨s, hs0⟩
      | succ j ih =>
        have hj : j ≤ Fintype.card V := Nat.le_of_succ_le hk
        have hlt : S j ⊂ S (j + 1) := ssubset_iff_subset_ne.mpr ⟨hmono j, hno j hj⟩
        have hclt : (S j).card < (S (j + 1)).card := Finset.card_lt_card hlt
        have := ih hj
        omega
    have hbig := hgrow (Fintype.card V) (le_refl _)
    have hbound : (S (Fintype.card V)).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  obtain ⟨k, hk_le, hSk⟩ := hfix
  have hclosed : ∀ u v, u ∈ S k → adj u v = true → v ∈ S k := by
    intro u v hu huv
    rw [hSk, hmemS]
    obtain ⟨p, hp⟩ := (hmemS k u).mp hu
    exact bfsWave_step adj verts hp huv (hverts v)
  have ht_in_Sk : t ∈ S k := by
    induction hreach with
    | refl =>
      rw [hmemS]
      exact ⟨[s], mem_bfsLayers_mono adj verts s (Nat.zero_le k) (List.mem_singleton_self _)⟩
    | tail _ hxy ih =>
      exact hclosed _ _ ih hxy
  obtain ⟨p, hp⟩ := (hmemS k t).mp ht_in_Sk
  exact ⟨p, mem_bfsLayers_mono adj verts s (le_trans hk_le hcard_le) hp⟩

end ComputableBFS

section AugmentingPathFinder

variable {V : Type*} [Fintype V]

/-- Residual adjacency Boolean test `0 < resCap N f u v`. -/
def resAdjBool (N : FlowNetwork V) (f : NetFlow N) (u v : V) : Bool :=
  decide (0 < resCap N f u v)

/-- `resAdjBool` reflects `resAdj`. -/
lemma resAdjBool_eq_true_iff (N : FlowNetwork V) (f : NetFlow N) (u v : V) :
    resAdjBool N f u v = true ↔ resAdj N f u v := by
  simp [resAdjBool, resAdj_iff]

variable [DecidableEq V]

/-- Computable finder for a simple augmenting path from `N.source` to `N.sink` using
breadth-first search over `verts`. -/
def findAugmentingPath (N : FlowNetwork V) (f : NetFlow N) (verts : List V) :
    Option (List V) :=
  (lookupPath (bfsLayers (resAdjBool N f) verts N.source verts.length) N.sink).map List.reverse

/-- Unfolding lemma for `findAugmentingPath`. -/
lemma findAugmentingPath_eq (N : FlowNetwork V) (f : NetFlow N) (verts : List V) :
    findAugmentingPath N f verts =
      (lookupPath (bfsLayers (resAdjBool N f) verts N.source verts.length) N.sink).map
        List.reverse := rfl

/-- Soundness: whenever `findAugmentingPath` returns `some p`, `p` is a valid simple
augmenting path from `N.source` to `N.sink`.

**Proof sketch.**
Unpack `Option.map_eq_some_iff` to obtain the reversed path `rev` with
`(N.sink, rev) ∈ bfsLayers ...` and `p = rev.reverse`. All four fields of
`IsAugmentingPath` follow directly from `validReached_bfsLayers` and `List.reverse`
identities (`head?_reverse`, `getLast?_reverse`, `nodup_reverse`). -/
theorem findAugmentingPath_sound (N : FlowNetwork V) (f : NetFlow N) (verts : List V)
    {p : List V} (h : findAugmentingPath N f verts = some p) :
    IsAugmentingPath N f p := by
  rw [findAugmentingPath_eq, Option.map_eq_some_iff] at h
  rcases h with ⟨rev, hlook, rfl⟩
  have hmem := mem_of_lookupPath_eq_some hlook
  have hval := validReached_bfsLayers (resAdjBool N f) verts N.source verts.length
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.head?_reverse]
    exact hval.last_eq N.sink rev hmem
  · rw [List.getLast?_reverse]
    exact hval.head_eq N.sink rev hmem
  · exact List.nodup_reverse.mpr (hval.nodup N.sink rev hmem)
  · intro e he
    exact (resAdjBool_eq_true_iff N f e.1 e.2).mp (hval.arcs_adj N.sink rev hmem e he)

/-- Completeness: whenever `verts` covers `V` and `N.sink` is reachable from `N.source` in
the residual graph, `findAugmentingPath` returns `some p`. -/
theorem findAugmentingPath_complete (N : FlowNetwork V) (f : NetFlow N) (verts : List V)
    (hverts : ∀ v : V, v ∈ verts) (hreach : resReach N f N.source N.sink) :
    ∃ p, findAugmentingPath N f verts = some p := by
  have hreach_bool :
      Relation.ReflTransGen (fun u v => resAdjBool N f u v = true) N.source N.sink :=
    Relation.ReflTransGen.mono (fun _ _ h => (resAdjBool_eq_true_iff N f _ _).mpr h) hreach
  obtain ⟨rev, hmem⟩ :=
    bfsLayers_complete (resAdjBool N f) verts hverts N.source N.sink hreach_bool
  have hisSome : (lookupPath (bfsLayers (resAdjBool N f) verts N.source verts.length) N.sink).isSome :=
    (lookupPath_isSome_iff _ N.sink).mpr ⟨rev, hmem⟩
  cases hlook : lookupPath (bfsLayers (resAdjBool N f) verts N.source verts.length) N.sink with
  | none => simp [hlook] at hisSome
  | some q => exact ⟨q.reverse, by simp [findAugmentingPath_eq, hlook]⟩

/-- Contrapositive of completeness: if `findAugmentingPath` returns `none` over a covering
vertex list `verts`, then `N.sink` is unreachable from `N.source` in the residual graph. -/
theorem not_resReach_of_findAugmentingPath_none (N : FlowNetwork V) (f : NetFlow N)
    (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (hnone : findAugmentingPath N f verts = none) :
    ¬ resReach N f N.source N.sink := by
  intro hreach
  obtain ⟨p, hp⟩ := findAugmentingPath_complete N f verts hverts hreach
  rw [hnone] at hp
  cases hp

end AugmentingPathFinder

section Example

private def searchExampleNetwork : FlowNetwork (Fin 4) where
  cap
    | 0, 1 => 3
    | 1, 2 => 2
    | 2, 3 => 4
    | _, _ => 0
  source := 0
  sink := 3
  source_ne_sink := by decide

private lemma searchExample_finds_path :
    findAugmentingPath searchExampleNetwork (NetFlow.zero searchExampleNetwork)
      (List.finRange 4) = some [0, 1, 2, 3] := by
  decide

end Example

end TCSlib.GraphTheory.Flow
