/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.Solver
import TCSlib.BooleanAnalysis.GaussianSpace.UniqueGames.Scan

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# From encoded Max-Cut instances to the SDP solver

## Main definitions

The two-entry rows of Max-Cut are precisely the rows of the existing
constraint scanner with an empty permutation table.

## Main results

Compute the unary vertex bound, number of edges, and signed entries of
the shifted integer matrix in polynomial time, retaining repeated edges.
Feed these to the integer SDP solver.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §11.7, (SDP) and the numerical tolerance preceding (11.34).
* [AB09] S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, §2.2.
-/

namespace BooleanAnalysis.GaussianSpace.MaxCut.Input

open Complexity Turing UniqueGames UniqueGames.Scan IntegerBalance

private abbrev Edge := Row 0
private abbrev unary (n : ℕ) := List.replicate n true

private def endpoints (e : Edge) := (e.val.left, e.val.right)
private def height (e : Edge) := max e.val.left e.val.right + 1

/-- The graph uses exactly the largest successor endpoint, or zero
if there are no edges. -/
private lemma vertex_cons (e : Edge) (L : List Edge) :
    maxCutVertexBound ((e :: L).map endpoints) =
      max (height e) (maxCutVertexBound (L.map endpoints)) := by
  simp only [maxCutVertexBound.eq_def, Std.Sat.CNF.numVars.eq_def, List.map_cons,
    List.flatMap_cons, List.map_nil, List.cons_append, List.nil_append, List.foldr_cons,
    endpoints, height, ← max_assoc, max_add_add_right]

private lemma vertex_pos {L : List Edge} (hl : L ≠ []) :
    0 < maxCutVertexBound (L.map endpoints) := by
  cases L with
  | nil => contradiction
  | cons e L =>
    rw [vertex_cons]
    exact lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)

/-- Reading all the rows gives the number of edges in unary, by emitting
one symbol per row. -/
private lemma edge_count {I : Type} {s : I → List Bool} {L : I → List Edge}
    (h : PolyTimeOn s (fun i => stream (L i))) :
    PolyTimeOn s (fun i => unary (L i).length) := by
  refine (flatMap_rows h (fun _ _ => [true]) (PolyTimeOn.const _ [true])).congr ?_
  intro i
  generalize L i = l
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.singleton_append, ih, List.length_cons,
      unary, List.replicate_succ]

/-- Count occurrences of an ordered pair using the two unary endpoint tests. -/
private lemma count_pair {I : Type} {s : I → List Bool} {L : I → List Edge} {x y : I → ℕ}
    (h : PolyTimeOn s (fun i => stream (L i)))
    (hx : PolyTimeOn s (fun i => unary (x i))) (hy : PolyTimeOn s (fun i => unary (y i))) :
    PolyTimeOn s (fun i => unary ((L i).map endpoints |>.count (x i, y i))) := by
  let w := fun i e => if endpoints e = (x i, y i) then [true] else []
  have hw := PolyTimeOn.refl (fun p : I × Edge => pairEncode (s p.1) (rowCode p.2.val))
  obtain ⟨ha, hb, _⟩ := read_row (e := fun p : I × Edge => p.2.val) hw.snd
  have hx' := ha.lenEq (hw.fst.trans (hx.reindex Prod.fst))
  have hy' := hb.lenEq (hw.fst.trans (hy.reindex Prod.fst))
  refine (flatMap_rows h w ?_).congr ?_
  · refine (hx'.branch (hy'.branch (PolyTimeOn.const _ [true]) (PolyTimeOn.const _ []))
      (PolyTimeOn.const _ [])).congr ?_
    intro p
    simp [w, endpoints, unary, ite_and]
  · intro i
    generalize L i = l
    induction l with
    | nil => rfl
    | cons e l ih =>
      by_cases he : endpoints e = (x i, y i)
      · simp [he, ih, w, unary, List.replicate_succ]
      · simp [he, ih, w]


/-- A maximizing row witnesses the vertex bound.
**Proof sketch.** Induct over the row list for each direction of the
maximum characterization. -/
private lemma vertex_eq {L : List Edge} (j : Fin L.length)
    (hj : ∀ l, height (L.get l) ≤ height (L.get j)) :
    maxCutVertexBound (L.map endpoints) = height (L.get j) := by
  have hmax (l : List Edge) (b : ℕ) :
      maxCutVertexBound (l.map endpoints) ≤ b ↔ ∀ e ∈ l, height e ≤ b := by
    induction l with
    | nil =>
      rw [show maxCutVertexBound ([].map endpoints) = 0 from rfl]
      simp
    | cons e es ih => rw [vertex_cons, max_le_iff, ih, List.forall_mem_cons]
  apply le_antisymm
  · apply (hmax _ _).mpr
    intro e he
    obtain ⟨l, rfl⟩ := List.mem_iff_get.mp he
    exact hj l
  · exact (hmax _ _).mp le_rfl _ (List.get_mem L j)

/-- Tabulate the two-endpoint maximum plus one in unary for every row. -/
private lemma height_table {I : Type} {s : I → List Bool} {L : I → List Edge}
    (h : PolyTimeOn s (fun i => stream (L i))) :
    PolyTimeOn s (fun i => BinArith.encWords
      (List.ofFn fun j => unary (height ((L i).get j)))) := by
  have hw := PolyTimeOn.refl (fun p : I × Edge => pairEncode (s p.1) (rowCode p.2.val))
  obtain ⟨ha, hb, _⟩ := read_row (e := fun p : I × Edge => p.2.val) hw.snd
  have hm : PolyTimeOn (fun p : I × Edge => pairEncode (s p.1) (rowCode p.2.val))
      (fun p => unary (max p.2.val.left p.2.val.right)) := by
    refine ((ha.lenLe hb).branch hb ha).congr ?_
    intro p
    simp only [List.length_replicate, decide_eq_true_eq, unary]
    split
    · next he => rw [max_eq_right he]
    · next he => rw [max_eq_left (le_of_not_ge he)]
  refine (flatMap_rows h (fun _ e => pairEncode (unary (height e)) [])
    ((hm.addU (PolyTimeOn.const _ (List.replicate 1 true))).pair
      (PolyTimeOn.const _ []))).congr ?_
  intro i
  rw [show (fun j => unary (height ((L i).get j))) =
    (fun e => unary (height e)) ∘ (L i).get from rfl, ← List.map_ofFn,
    List.ofFn_get, BinArith.encWords.eq_def, List.flatMap_map]

/-- The vertex bound of a nonempty stream is polynomial-time computable
in unary.
**Proof sketch.** Use the signed maximum routine on the row heights, then
look up the winning unary height. -/
private lemma vertex_word {I : Type} {s : I → List Bool} {L : I → List Edge}
    (h : PolyTimeOn s (fun i => stream (L i))) (hne : ∀ i, L i ≠ []) :
    PolyTimeOn s (fun i => unary (maxCutVertexBound ((L i).map endpoints))) := by
  have hh := height_table h
  have hw := PolyTimeOn.refl (fun r : (i : I) × Fin (L i).length =>
    pairEncode (s r.1) (unary r.2.val))
  have hs := (hw.fst.trans (hh.reindex Sigma.fst)).get hw.snd
  obtain ⟨j, hj, hm⟩ := (edge_count h).argMaxZ
    (a := fun i l => (height ((L i).get l) : ℤ))
    (fun i => List.length_pos_iff.mpr (hne i)) hs.toBits.natZ
  refine (hh.get hj).congr fun i => ?_
  rw [vertex_eq (j i) (fun l => Int.ofNat_le.mp (hm i l))]


private abbrev dim (L : List Edge) := maxCutVertexBound (L.map endpoints)

private def initial (L : List Edge) (t : ℕ) : Matrix (Fin (dim L)) (Fin (dim L)) ℤ :=
  Matrix.of fun i j =>
    let d := denominator (scale (dim L) t)
    if i = j then ((2 * L.length : ℕ) : ℤ) * d * shift (dim L)
    else -((((L.map endpoints).count (i.val, j.val) +
        (L.map endpoints).count (j.val, i.val) : ℕ) : ℤ) * d)

/-- The initial matrix is obtained by looking up the two directed
multiplicities of each pair.
**Proof sketch.** Compare the indices to identify diagonal entries;
else count both orientations, add, scale and negate. -/
private lemma initial_word {I : Type} {s : I → List Bool} {L : I → List Edge}
    (h : PolyTimeOn s (fun i => stream (L i))) (hne : ∀ i, L i ≠ []) (t : ℕ) :
    PolyTimeOn s (fun i => matrixWord (initial (L i) t)) := by
  have hn := vertex_word h hne
  obtain ⟨_, hK, hd, _⟩ := sizes hn t
  have hm := ((PolyTimeOn.const s (List.replicate 2 true)).mulU (edge_count h))
  have diag := (hm.toBits.natZ.mulZ hd.toBits.natZ).mulZ hK.toBits.natZ
  apply hn.matrix
  let R := (i : I) × Fin (dim (L i)) × Fin (dim (L i))
  have hw := PolyTimeOn.refl (fun r : R => pairEncode (pairEncode (s r.1)
    (unary r.2.1.val)) (unary r.2.2.val))
  have hs := hw.fst.fst.trans (h.reindex (fun r : R => r.1))
  have h1 := count_pair hs hw.fst.snd hw.snd
  have h2 := count_pair hs hw.snd hw.fst.snd
  have hmul := ((h1.addU h2).toBits.natZ.mulZ
    (hw.fst.fst.trans (hd.toBits.natZ.reindex (fun r : R => r.1)))).negZ
  refine ((hw.fst.snd.lenEq hw.snd).branch
    (hw.fst.fst.trans (diag.reindex (fun r : R => r.1))) hmul).congr ?_
  rintro ⟨i, u, v⟩
  simp only [unary, List.length_replicate, decide_eq_true_eq, ← Fin.ext_iff,
    initial, Matrix.of_apply, apply_ite signedWord]

private lemma initial_off {L : List Edge} (hne : L ≠ []) (t : ℕ)
    (u v : Fin (dim L)) (huv : u ≠ v) :
    (initial L t u v : ℝ) = -((2 * L.length : ℕ) : ℝ) * denominator (scale (dim L) t) *
      (maxCutGraph (L.map endpoints)).edgeWeight u v := by
  simp only [initial, Matrix.of_apply, if_neg huv, maxCutGraph.eq_def, List.length_map]
  have := List.length_pos_iff.mpr hne
  push_cast
  field_simp

/-- On nonempty streams the matrix machine produces normalized rows
of additive SDP error at most 1/t. [OD14, §11.7, (SDP)]
**Proof sketch.** Apply the integer solver to the computed dimension,
twice the edge count and the initial matrix. -/
private lemma solve_stream {I : Type} {s : I → List Bool} {L : I → List Edge}
    (h : PolyTimeOn s (fun i => stream (L i))) (hne : ∀ i, L i ≠ [])
    (hg : ∀ i, IsValid (maxCutGraph ((L i).map endpoints)))
    {t : ℕ} (ht : 0 < t) (k : ℕ) :
    ∃ S : List Bool → List Bool, PolyTimeComputable S ∧
      ∀ i, ∃ (V : Fin (dim (L i)) → Fin (dim (L i)) → ℤ)
        (U : Fin (dim (L i)) → EuclideanSpace ℝ (Fin (dim (L i)))),
        S (s i) = IntegerRounding.encode k V ∧ IsSDPAssignment U ∧
        (∀ u, ∃ c : ℝ, 0 < c ∧ ∀ j, U u j = c * V u j) ∧
        sdpOptimum (maxCutGraph ((L i).map endpoints)) - 1 / t ≤
          sdpValue (maxCutGraph ((L i).map endpoints)) U := by
  have hm := (PolyTimeOn.const s (List.replicate 2 true)).mulU (edge_count h)
  exact solve hg ht k (vertex_word h hne) (fun i => vertex_pos (hne i)) hm
    (fun i => Nat.mul_pos (by decide) (List.length_pos_iff.mpr (hne i)))
    (initial_word h hne t) (fun i => initial_off (hne i) t)
    (fun i u => by simp only [initial, Matrix.of_apply, if_true])


/-- Every loop-free edge list is a scanner stream with empty tables.
**Proof sketch.** Attach the loop-free certificates to the two-field
rows. The two codecs then serialize identical lists of natural numbers. -/
private lemma edge_stream (E : List (ℕ × ℕ)) (h : ∀ e ∈ E, e.1 ≠ e.2) :
    ∃ L : List Edge, L.map endpoints = E ∧ stream L = encodeMaxCut E := by
  let row := fun e : {p // p ∈ E} =>
    (⟨⟨e.val.1, e.val.2, []⟩, h e.val e.property, List.Perm.refl []⟩ : Edge)
  refine ⟨E.attach.map row, ?_, ?_⟩
  · rw [List.map_map]
    exact List.attach_map_subtype_val E
  · rw [stream_eq, encodeUniqueGame.eq_def, encodeMaxCut.eq_def]
    rw [List.map_map, List.map_map]
    exact congrArg encodeNatRows (List.attach_map_val (l := E) (f := fun e => [e.1, e.2]))

/-- For each positive inverse tolerance and fixed random block size a
single polynomial-time machine computes integer rows on every encoded
nonempty loop-free graph, with normalized SDP value within 1/t of optimum.
[OD14, §11.7, numerical tolerance preceding (11.34)]

**Proof sketch.** Use the scanner solver on the family of nonempty valid
streams, and represent every encoded edge list by such a stream. -/
theorem solve_encoded {t : ℕ} (ht : 0 < t) (k : ℕ) :
    ∃ S : List Bool → List Bool, PolyTimeComputable S ∧
      ∀ E : List (ℕ × ℕ), (∀ e ∈ E, e.1 ≠ e.2) → E ≠ [] → IsValid (maxCutGraph E) →
        ∃ (V : Fin (maxCutVertexBound E) → Fin (maxCutVertexBound E) → ℤ)
          (U : Fin (maxCutVertexBound E) → EuclideanSpace ℝ (Fin (maxCutVertexBound E))),
          S (encodeMaxCut E) = IntegerRounding.encode k V ∧ IsSDPAssignment U ∧
          (∀ u, ∃ c : ℝ, 0 < c ∧ ∀ j, U u j = c * V u j) ∧
          sdpOptimum (maxCutGraph E) - 1 / t ≤ sdpValue (maxCutGraph E) U := by
  let I := {L : List Edge // L ≠ [] ∧ IsValid (maxCutGraph (L.map endpoints))}
  obtain ⟨S, hS, hs⟩ := solve_stream (L := fun i : I => i.val)
    (PolyTimeOn.refl _) (fun i => i.property.1) (fun i => i.property.2) ht k
  refine ⟨S, hS, ?_⟩
  intro E hloop hne hg
  obtain ⟨L, rfl, he⟩ := edge_stream E hloop
  have hn : L ≠ [] := fun h => hne (by rw [h, List.map_nil])
  rw [← he]
  exact hs ⟨L, hn, hg⟩


end BooleanAnalysis.GaussianSpace.MaxCut.Input
