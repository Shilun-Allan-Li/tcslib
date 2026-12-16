/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.UniqueGamesDefinitions
import TCSlib.Complexity.ClassNP.PolyTimeOn
import TCSlib.Complexity.ClassNP.Transducer

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Scanning encoded Unique Games rows in polynomial time

## Main definitions

* `Row` is a valid constraint with the alphabet size fixed.
* `rowCode` and `stream` describe the existing binary encoding one row at a time.

## Main results

A polynomial-time computation on each encoded row can be concatenated over
a game. The proof uses the bounded emission loop of the machine library.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014, §7.3, Ex. 7.30(h), §11.7, Thm. 11.74 and Ex. 11.36.
-/

namespace BooleanAnalysis.GaussianSpace.UniqueGames

open scoped BigOperators
open Complexity Turing Std.Sat

namespace Scan

variable {q : ℕ}

/-- A row carries the validity certificate required by the parser. [OD14, §7.3] -/
abbrev Row (q : ℕ) := {e : UniqueGameConstraint // e.Valid q}

/-- The row type consists precisely of the valid constraints for this alphabet. -/
lemma Row_eq (q : ℕ) : Row q = {e : UniqueGameConstraint // e.Valid q} := rfl

/-- A list of natural numbers is a sequence of positive-polarity CNF literals. -/
def fields (ns : List ℕ) : List Bool :=
  ns.flatMap fun n => CNF.serializeLit (n, true)

/-- Empty fields emit nothing. -/
lemma fields_nil : fields [] = [] := rfl

/-- Each field emits a unary successor and the two-bit polarity suffix. -/
lemma fields_cons (n : ℕ) (ns : List ℕ) :
    fields (n :: ns) = List.replicate (n + 1) true ++ false :: true :: fields ns := by
  simp [fields, CNF.serializeLit.eq_def]

/-- One game row, including its start bit and terminator. [OD14, §7.3] -/
def rowCode (e : UniqueGameConstraint) : List Bool :=
  true :: (fields (e.left :: e.right :: e.table) ++ [false])

/-- A game row starts with the two endpoints and ends with its permutation table. -/
lemma rowCode_eq (e : UniqueGameConstraint) :
    rowCode e = true :: (fields (e.left :: e.right :: e.table) ++ [false]) := rfl

/-- A stream contains the encoded rows and one formula terminator. -/
def stream (L : List (Row q)) : List Bool := L.flatMap (fun e => rowCode e.val) ++ [false]

/-- The stream is exactly the original game encoding. -/
lemma stream_eq (L : List (Row q)) :
    stream L = encodeUniqueGame (L.map Subtype.val) := by
  simp [stream, rowCode_eq, fields, encodeUniqueGame.eq_def, encodeNatRows.eq_def,
    CNF.serialize.eq_def, CNF.serializeClause.eq_def, List.flatMap_map, Function.comp_def]

/-- The empty stream consists of a single false bit. -/
lemma stream_nil : stream ([] : List (Row q)) = [false] := rfl

/-- A nonempty stream consists of one complete row followed by the tail stream. -/
lemma stream_cons (e : Row q) (L : List (Row q)) :
    stream (e :: L) = rowCode e.val ++ stream L := by simp [stream]

variable {I : Type} {s : I → List Bool}

/-- Skip a unary run and its terminating zero with a two-state transducer.
The first zero switches from discarding bits to copying them. -/
private lemma skip_run {n : I → ℕ} {w : I → List Bool}
    (h : PolyTimeOn s (fun i => List.replicate (n i) true ++ false :: w i)) :
    PolyTimeOn s w := by
  let δ (c b : Bool) := c || !b
  let o (c b : Bool) := if c then some b else none
  apply (h.map (polyTimeComputable_transduce δ o false)).congr
  intro i
  generalize n i = k
  induction k with
  | zero =>
    rw [List.replicate_zero, List.nil_append, transduce_cons]
    exact transduce_of_copy δ o true (fun _ => rfl) (fun _ => rfl) _
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, transduce_cons]
    exact ih

/-- Drop the fields of a fixed-width row, leaving the arbitrary suffix. -/
private lemma skip_fields (m : ℕ) {ns : I → List ℕ} {w : I → List Bool}
    (hlen : ∀ i, (ns i).length = m)
    (h : PolyTimeOn s (fun i => fields (ns i) ++ w i)) : PolyTimeOn s w := by
  induction m generalizing ns with
  | zero =>
    exact h.congr fun i => by simp [List.length_eq_zero_iff.mp (hlen i), fields_nil]
  | succ m ih =>
    have decomp (i : I) : ns i = (ns i).headD 0 :: (ns i).tail := by
      cases he : ns i with
      | nil => have hi := hlen i; simp [he] at hi
      | cons => rfl
    have tail := h.congr (g := fun i => List.replicate ((ns i).headD 0 + 1) true ++
        false :: true :: (fields (ns i).tail ++ w i)) fun i => by
      conv_lhs => rw [decomp i, fields_cons]
      simp
    apply ih (ns := fun i => (ns i).tail) (fun i => by simp [hlen])
    exact (skip_run tail).map polyTimeComputable_tail

/-- Split off a nonempty stream's first row. The fixed width follows from
the permutation certificate. First skip the row, then recover the prefix
by subtracting the remaining length. -/
private lemma split_row {e : I → Row q} {L : I → List (Row q)}
    (h : PolyTimeOn s (fun i => stream (e i :: L i))) :
    PolyTimeOn s (fun i => rowCode (e i).val) ∧ PolyTimeOn s (fun i => stream (L i)) := by
  have full := h.congr (fun i => stream_cons (e i) (L i))
  have width (i : I) :
      ((e i).val.left :: (e i).val.right :: (e i).val.table).length = q + 2 := by
    simp [(e i).property.2.length_eq]
  have rest := skip_fields (q + 2) (w := fun i => false :: stream (L i)) width
    ((full.map polyTimeComputable_tail).congr (fun i => by simp [rowCode_eq]))
  have tail : PolyTimeOn s (fun i => stream (L i)) := rest.map polyTimeComputable_tail
  exact ⟨full.strip tail, tail⟩

/-- Split on the leading stream bit while preserving a fixed context. -/
private lemma stream_cases (s : I → List Bool) (f : I → List (Row q) → List Bool)
    (nil : PolyTimeOn s (fun i => f i []))
    (cons : PolyTimeOn (fun t : I × Row q × List (Row q) =>
        pairEncode (s t.1) (stream (t.2.1 :: t.2.2))) (fun t => f t.1 (t.2.1 :: t.2.2))) :
    PolyTimeOn (fun t : I × List (Row q) => pairEncode (s t.1) (stream t.2))
      (fun t => f t.1 t.2) := by
  obtain ⟨N, hn, en⟩ := nil
  obtain ⟨C, hc, ec⟩ := cons
  refine ⟨_, polyTimeComputable_ite (polyTimeComputable_headD.comp polyTimeComputable_pairSndD)
    hc (hn.comp polyTimeComputable_pairFstD), ?_⟩
  rintro ⟨i, _ | ⟨e, L⟩⟩
  · simp [stream_nil, en]
  · have hd : (stream (e :: L)).headD false = true := by rw [stream_cons, rowCode_eq]; rfl
    simpa only [pairSndD_pairEncode, hd, if_true] using ec (i, e, L)

/-- Concatenate a computation over all constraints of an encoded game, with
the source word available alongside each row. [OD14, §7.3, Ex. 7.30(h)]

**Proof sketch.** Pair the fixed source with the unprocessed suffix. On the
leading true bit, emit the result for the first row and remove that row.
The single false terminator is a fixed point emitting the empty word.
Apply the polynomial-time scan rule. -/
lemma flatMap_rows {L : I → List (Row q)} (h : PolyTimeOn s (fun i => stream (L i)))
    (w : I → Row q → List Bool)
    (hw : PolyTimeOn (fun p : I × Row q => pairEncode (s p.1) (rowCode p.2.val))
      (fun p => w p.1 p.2)) : PolyTimeOn s (fun i => (L i).flatMap (w i)) := by
  let src (p : I × List (Row q)) := pairEncode (s p.1) (stream p.2)
  let next (p : I × List (Row q)) := (p.1, p.2.tail)
  let emit (i : I) (xs : List (Row q)) := match xs with
    | [] => []
    | e :: _ => w i e
  let input (t : I × Row q × List (Row q)) := pairEncode (s t.1) (stream (t.2.1 :: t.2.2))
  have fixed : PolyTimeOn input (fun t => s t.1) := (PolyTimeOn.refl input).fst
  obtain ⟨head, tail⟩ := split_row (s := input) (q := q) (e := fun t => t.2.1) (L := fun t => t.2.2)
    (PolyTimeOn.refl input).snd
  have step : PolyTimeOn src (fun p => src (next p)) :=
    stream_cases s (fun i xs => pairEncode (s i) (stream xs.tail))
      ((PolyTimeOn.refl s).pair (PolyTimeOn.const s [false])) (fixed.pair tail)
  have chunk : PolyTimeOn src (fun p => emit p.1 p.2) :=
    stream_cases s emit (PolyTimeOn.const s [])
      ((fixed.pair head).trans (hw.reindex (fun t : I × Row q × List (Row q) => (t.1, t.2.1))))
  have run : PolyTimeOn src (fun p => p.2.flatMap (w p.1)) := by
    apply PolyTimeOn.scan next step chunk
    · rintro ⟨i, _ | ⟨e, xs⟩⟩ <;> rfl
    · rintro ⟨i, _ | ⟨e, xs⟩⟩ <;> simp [src, next, length_pairEncode, stream_cons]
    · rintro ⟨i, _ | ⟨e, xs⟩⟩ <;> simp [src, next, length_pairEncode, stream_cons, rowCode_eq]
      omega
  exact ((PolyTimeOn.refl s).pair h).trans (run.reindex (fun i => (i, L i)))

/-- Read a positive-polarity CNF literal in unary and return the remaining
fields. Strip the suffix starting at its delimiter, then drop the extra one. -/
private lemma split_literal {n : I → ℕ} {w : I → List Bool}
    (h : PolyTimeOn s (fun i => List.replicate (n i + 1) true ++ false :: true :: w i)) :
    PolyTimeOn s (fun i => List.replicate (n i) true) ∧ PolyTimeOn s w := by
  have rest := skip_run h
  have tail := (PolyTimeOn.const s [false]).append rest
  exact ⟨(h.strip tail).map polyTimeComputable_tail, rest.map polyTimeComputable_tail⟩

/-- The row code provides both endpoints in unary and the encoded permutation
table with its terminator. [OD14, §7.3, Ex. 7.30(h)] -/
lemma read_row {e : I → UniqueGameConstraint} (h : PolyTimeOn s (fun i => rowCode (e i))) :
    PolyTimeOn s (fun i => List.replicate (e i).left true) ∧
    PolyTimeOn s (fun i => List.replicate (e i).right true) ∧
    PolyTimeOn s (fun i => fields (e i).table ++ [false]) := by
  have data := h.map polyTimeComputable_tail
  simp only [rowCode_eq, List.drop_succ_cons, List.drop_zero, fields_cons, List.append_assoc,
    List.cons_append] at data
  obtain ⟨left, rest⟩ := split_literal data
  exact ⟨left, split_literal rest⟩

end Scan
end BooleanAnalysis.GaussianSpace.UniqueGames
