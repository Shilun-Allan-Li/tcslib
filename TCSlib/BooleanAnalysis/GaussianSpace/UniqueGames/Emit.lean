/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.UniqueGames.Edges
import TCSlib.BooleanAnalysis.GaussianSpace.UniqueGames.Scan
import Mathlib.Data.List.Permutation

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Polynomial-time emission of the rounded Max-Cut instance

## Main definitions

The emitter uses the existing encodings and the fixed integer frequency table.

## Main results

For every fixed alphabet and frequency table one polynomial-time machine
produces the encoded edge list on every valid encoded game.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014, §7.3, Ex. 7.30(h), §11.7, Thm. 11.74 and Ex. 11.36.
-/

namespace BooleanAnalysis.GaussianSpace.UniqueGames

open scoped BigOperators
open Complexity Turing Scan Std.Sat

variable {q : ℕ}

variable {I : Type} {s : I → List Bool}

/-- Positive-polarity fields are injective, by parsing a single CNF clause. -/
private lemma fields_injective : Function.Injective fields := by
  intro a b h
  let clause (ns : List ℕ) := ns.map fun n => (n, true)
  have he : CNF.serialize [clause a] = CNF.serialize [clause b] := by
    unfold fields at h
    simp only [CNF.serialize.eq_def, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      CNF.serializeClause.eq_def, clause, List.flatMap_map, h]
  have hc := congrArg CNF.parse he
  simp only [CNF.parse_serialize, Option.some.injEq, List.cons.injEq, and_true] at hc
  simpa [clause, Function.comp_def] using congrArg (List.map Prod.fst) hc

/-- On valid rows the offset of a fixed query depends only on the encoded
permutation table, of which there are finitely many. [OD14, §7.3]

**Proof sketch.** Equality of the table codes gives equality of the permutation
on every label. Enumerate permutations of the finite range, then apply the
fixed-word lookup machine. -/
private lemma query_word {e : I → Row q}
    (h : PolyTimeOn s (fun i => rowCode (e i).val)) (x : BoolCube q) :
    PolyTimeOn s (fun i => List.replicate (query (e i).val x) true) := by
  let key (ns : List ℕ) := fields ns ++ [false]
  let idx (i : I) := key (e i).val.table
  let offset (i : I) := List.replicate
    (Fintype.equivFin (BoolCube q) (fun j => x (permutation q (e i).val j))).val true
  have factor : Function.FactorsThrough offset idx := by
    intro i j he
    have ht : (e i).val.table = (e j).val.table :=
      fields_injective (List.append_cancel_right he)
    have hp : permutation q (e i).val = permutation q (e j).val := by
      ext a
      have ha := permutation_eq (e i).property a
      rw [ht, permutation_eq (e j).property] at ha
      exact (Option.some.inj ha).symm
    simp only [offset, hp]
  obtain ⟨_, right, table⟩ := read_row h
  have hit (i : I) : idx i ∈ (List.range q).permutations.map key :=
    List.mem_map_of_mem (List.mem_permutations.mpr (e i).property.2)
  have lookup := (table.lookup _ hit (Function.extend idx offset (fun _ => []))).congr
    (factor.extend_apply _)
  exact ((right.scale (Fintype.card (BoolCube q))).append lookup).congr fun i => by
    simp [offset, query_eq, vertex_eq]

/-- One emitted edge uses two unary endpoint fields. [OD14, §11.7] -/
private def edgeWord (e : ℕ × ℕ) : List Bool := true :: (fields [e.1, e.2] ++ [false])

/-- Concatenating the edge words and adding a terminator gives the prescribed
Max-Cut encoding. -/
private lemma encode_edges (E : List (ℕ × ℕ)) :
    encodeMaxCut E = E.flatMap edgeWord ++ [false] := by
  simp [encodeMaxCut.eq_def, encodeNatRows.eq_def, CNF.serialize.eq_def,
    CNF.serializeClause.eq_def, List.flatMap_map, Function.comp_def]
  congr 1
  funext e
  simp [edgeWord, fields]

/-- Assemble a single encoded edge from two unary words. -/
private lemma edge_word {u v : I → ℕ}
    (hu : PolyTimeOn s (fun i => List.replicate (u i) true))
    (hv : PolyTimeOn s (fun i => List.replicate (v i) true)) :
    PolyTimeOn s (fun i => edgeWord (u i, v i)) := by
  apply ((PolyTimeOn.const s [true, true]).append (hu.append
    ((PolyTimeOn.const s [false, true, true]).append
      (hv.append (PolyTimeOn.const s [false, true, false]))))).congr
  intro i
  simp [edgeWord, fields_cons, fields_nil, List.replicate_succ]

/-- A fixed pair of cube points produces a unary quotient number of copies
of the corresponding edge, except when the two vertex numbers agree.
[OD14, §11.7, Ex. 11.36] -/
private lemma query_copies {m d u v : I → ℕ}
    (hm : PolyTimeOn s (fun i => List.replicate (m i) true))
    (hd : PolyTimeOn s (fun i => List.replicate (d i) true))
    (hu : PolyTimeOn s (fun i => List.replicate (u i) true))
    (hv : PolyTimeOn s (fun i => List.replicate (v i) true)) (k : ℕ) :
    PolyTimeOn s (fun i => (if u i ≠ v i then
      List.replicate (copies (m i) (d i) k) (u i, v i) else []).flatMap edgeWord) := by
  have many := (edge_word hu hv).repeatDiv (hm.scale k) hd
  apply ((hu.lenEq hv).branch (PolyTimeOn.const s []) many).congr
  intro i
  by_cases he : u i = v i <;> simp [he, copies_eq, List.flatMap_replicate]

/-- Each constraint pair has a fixed table of queries to run through.
[OD14, §11.7, Ex. 11.36] -/
private lemma emit_block {m d : I → ℕ} {e a : I → Row q}
    (hm : PolyTimeOn s (fun i => List.replicate (m i) true))
    (hd : PolyTimeOn s (fun i => List.replicate (d i) true))
    (he : PolyTimeOn s (fun i => rowCode (e i).val))
    (ha : PolyTimeOn s (fun i => rowCode (a i).val))
    (k : BoolCube q × BoolCube q → ℕ) :
    PolyTimeOn s (fun i =>
      (edgeBlock (m i) (d i) k (e i).val (a i).val).flatMap edgeWord) := by
  simp only [edgeBlock_eq, List.flatMap_assoc]
  apply PolyTimeOn.fixed
  intro z
  exact query_copies hm hd (query_word he z.1) (query_word ha z.2) (k z)

/-- The number of rows is computable in unary. Emit a single bit per row. -/
private lemma size_word {L : I → List (Row q)} (h : PolyTimeOn s (fun i => stream (L i))) :
    PolyTimeOn s (fun i => List.replicate (L i).length true) := by
  apply (flatMap_rows h (fun _ _ => [true]) (PolyTimeOn.const _ [true])).congr
  intro i
  induction L i with
  | nil => rfl
  | cons e es ih => simp [List.replicate_succ, ih]

/-- The left degree is computable in unary. Scan the rows and emit a bit
whenever the two left endpoint lengths agree. [OD14, §7.3] -/
private lemma degree_word {L : I → List (Row q)} {e : I → Row q}
    (h : PolyTimeOn s (fun i => stream (L i))) (he : PolyTimeOn s (fun i => rowCode (e i).val)) :
    PolyTimeOn s (fun i =>
      List.replicate (star ((L i).map Subtype.val) (e i).val.left).card true) := by
  let src (p : I × Row q) := pairEncode (s p.1) (rowCode p.2.val)
  have first : PolyTimeOn src (fun p => rowCode (e p.1).val) :=
    (PolyTimeOn.refl src).fst.trans (he.reindex Prod.fst)
  have second : PolyTimeOn src (fun p => rowCode p.2.val) := (PolyTimeOn.refl src).snd
  have test := (read_row second).1.lenEq (read_row first).1
  have bits := (test.branch (PolyTimeOn.const src [true]) (PolyTimeOn.const src [])).congr
    (g := fun p => if p.2.val.left = (e p.1).val.left then [true] else []) (by intro i; simp)
  apply (flatMap_rows h (fun i a => if a.val.left = (e i).val.left then [true] else []) bits).congr
  intro i
  rw [star_card]
  induction L i with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : a.val.left = (e i).val.left <;> simp [ha, ih, List.replicate_succ]

/-- With a first row fixed, scan the partners and concatenate blocks for
matching left endpoints. [OD14, §7.3, Ex. 7.30(h)] -/
private lemma emit_partners {L : I → List (Row q)} {e : I → Row q}
    (h : PolyTimeOn s (fun i => stream (L i))) (he : PolyTimeOn s (fun i => rowCode (e i).val))
    (k : BoolCube q × BoolCube q → ℕ) :
    PolyTimeOn s (fun i => (L i).flatMap fun a =>
      (if a.val.left = (e i).val.left then
        edgeBlock (L i).length (star ((L i).map Subtype.val) (e i).val.left).card
          k (e i).val a.val else []).flatMap edgeWord) := by
  apply flatMap_rows h
  let src (p : I × Row q) := pairEncode (s p.1) (rowCode p.2.val)
  have fixed : PolyTimeOn src (fun p => s p.1) := (PolyTimeOn.refl src).fst
  have first := fixed.trans (he.reindex Prod.fst)
  have second : PolyTimeOn src (fun p => rowCode p.2.val) := (PolyTimeOn.refl src).snd
  have test := (read_row second).1.lenEq (read_row first).1
  have block := emit_block (fixed.trans ((size_word h).reindex Prod.fst))
    (fixed.trans ((degree_word h he).reindex Prod.fst)) first second k
  apply (test.branch block (PolyTimeOn.const src [])).congr
  intro p
  by_cases hp : p.2.val.left = (e p.1).val.left <;> simp [hp]

/-- The fixed frequency table yields one polynomial-time machine on all
valid games over the given alphabet. [OD14, §7.3, Ex. 7.30(h), §11.7, Ex. 11.36]

**Proof sketch.** The outer scan selects the first row. Keep the entire input
as context for the partner scan and the degree and length computations. The
inner scan emits the fixed-table queries for matching partners. Concatenate
their edge encodings and append the formula terminator. Validity proofs enter
only the correctness argument, never the machine input. -/
theorem emit_testEdges (k : BoolCube q × BoolCube q → ℕ) :
    ∃ g : List Bool → List Bool, PolyTimeComputable g ∧
      ∀ G : List UniqueGameConstraint, (∀ e ∈ G, e.Valid q) →
        g (encodeUniqueGame G) = encodeMaxCut (testEdges k G) := by
  have run : PolyTimeOn (stream (q := q)) (fun L =>
      encodeMaxCut (testEdges k (L.map Subtype.val))) := by
    simp only [encode_edges, testEdges_eq, List.flatMap_map, List.flatMap_assoc, List.length_map]
    apply PolyTimeOn.append _ (PolyTimeOn.const _ [false])
    apply flatMap_rows (PolyTimeOn.refl stream)
    let src (p : List (Row q) × Row q) := pairEncode (stream p.1) (rowCode p.2.val)
    have left : PolyTimeOn src (fun p => stream p.1) := (PolyTimeOn.refl src).fst
    have right : PolyTimeOn src (fun p => rowCode p.2.val) := (PolyTimeOn.refl src).snd
    exact emit_partners left right k
  obtain ⟨g, hg, good⟩ := run
  refine ⟨g, hg, fun G hG => ?_⟩
  simpa [stream_eq] using good (G.attachWith (fun e => e.Valid q) hG)


end BooleanAnalysis.GaussianSpace.UniqueGames
