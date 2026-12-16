/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.Basic
import TCSlib.Complexity.ClassP.BinaryArith.Loops

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Integer hyperplane rounding in polynomial time

## Main definitions

Integer coefficients use a pair of unary words for their positive and
negative parts. Each entry also carries its offset into the random tape.
The row list uses the existing binary arithmetic word encoding.

## Main results

A fixed integer direction table can be evaluated and the resulting signs
emitted by a polynomial-time binary transducer.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §11.7, (11.34), implemented with integer dot products.
* [AB09] S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, Definition 1.3.
-/

namespace BooleanAnalysis.GaussianSpace.MaxCut

open Complexity Complexity.BinArith Turing

/-- Round integer rows by the signs of their dot products with an integer
direction, using the consecutive k-bit blocks of the random tape.
[OD14, (11.34), finite-precision variant] -/
def integerCut {k n : ℕ} (z : BoolCube k → ℤ) (V : Fin n → Fin n → ℤ)
    (r : List Bool) (v : Fin n) : Bool :=
  decide (0 ≤ ∑ i, V v i * z (fun j => r.getD (j.val + k * i.val) false))

/-- Each output bit tests a nonnegative integer dot product. -/
lemma integerCut_eq {k n : ℕ} (z : BoolCube k → ℤ) (V : Fin n → Fin n → ℤ)
    (r : List Bool) (v : Fin n) :
    integerCut z V r v =
      decide (0 ≤ ∑ i, V v i * z (fun j => r.getD (j.val + k * i.val) false)) := rfl

namespace IntegerRounding

/-- The paired-word code doubles data bits and separates words by unequal
bits. This scan copies just one bit of each equal pair. -/
private def flattenWords : List Bool → List Bool :=
  transduce (fun s b => if s.isSome then none else some b)
    (fun s b => if s = some b then some b else none) (none : Option Bool)

private lemma flatten_pair (w r : List Bool) :
    flattenWords (pairEncode w r) = w ++ flattenWords r := by
  rw [pairEncode_eq]
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> exact congrArg (List.cons _) ih

/-- The scan removes the framing of an encoded word list. -/
private lemma flatten_encWords (ws : List (List Bool)) :
    flattenWords (encWords ws) = ws.flatten := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [encWords_cons, flatten_pair, ih, List.flatten_cons]

/-- Apply the existing list map, then remove word boundaries. -/
private lemma map_emit {g : List Bool → List Bool} (hg : PolyTimeComputable g) :
    PolyTimeComputable (fun s => flattenWords (mapW g s)) :=
  (polyTimeComputable_transduce _ _ _).comp (polyTimeComputable_mapW hg)

/-- Branch on a fixed number of polynomial-time Boolean tests.
**Proof sketch.** The first bit selects one of two smaller decision trees. -/
private lemma fixed_choice {k : ℕ} (b : List Bool → BoolCube k)
    (hb : ∀ j, PolyTimeComputable fun w => [b w j])
    (f : BoolCube k → List Bool → List Bool) (hf : ∀ v, PolyTimeComputable (f v)) :
    PolyTimeComputable (fun w => f (b w) w) := by
  induction k with
  | zero =>
    convert hf (fun _ => false) using 1
    ext w
    rw [Subsingleton.elim (b w) (fun _ => false)]
  | succ k ih =>
    have branch (x : Bool) := ih (fun w i => b w i.succ) (fun i => hb i.succ)
      (fun v => f (Fin.cons x v)) (fun v => hf _)
    convert polyTimeComputable_ite (hb 0) (branch true) (branch false) using 1
    funext w
    have h : Fin.cons (b w 0) (fun i : Fin k => b w i.succ) = b w := by
      funext i
      cases i using Fin.cases <;> simp
    cases hx : b w 0 <;> rw [hx] at h <;> simp [h]

/-- The random block starts at the unary offset stored in the entry. -/
private def block {k : ℕ} (s : List Bool) : BoolCube k :=
  fun j => (pairFstD s).getD (j.val + (pairFstD (pairSndD s)).length) false

private lemma block_bit {k : ℕ} (j : Fin k) :
    PolyTimeComputable (fun s => [block s j]) := by
  have h := polyTimeComputable_dropPrefixByLength.comp
    (polyTimeComputable_slot2.pairEncode polyTimeComputable_pairFstD)
  convert polyTimeComputable_headD.comp ((polyTimeComputable_drop j.val).comp h) using 1
  funext s
  simp [block, Function.comp_def, PrefixByLength.drop.eq_def, List.headD_eq_head?_getD,
    List.getD_eq_getElem?_getD, List.head?_drop, Nat.add_comm]

/-- For multiplier d, emit a word of length max(0, d times the coefficient). -/
private def contribution (d : ℤ) (s : List Bool) : List Bool :=
  let v := pairSndD (pairSndD s)
  mulU (pairEncode (List.replicate d.natAbs true)
    (if 0 ≤ d then pairFstD v else pairSndD v))

private lemma contribution_poly (d : ℤ) : PolyTimeComputable (contribution d) := by
  unfold contribution
  by_cases hd : 0 ≤ d
  · simp only [if_pos hd]
    exact polyTimeComputable_app polyTimeComputable_mulU
      ((polyTimeComputable_const (List.replicate d.natAbs true)).pairEncode
      (polyTimeComputable_app polyTimeComputable_pairFstD polyTimeComputable_slot3))
  · simp only [if_neg hd]
    exact polyTimeComputable_app polyTimeComputable_mulU
      ((polyTimeComputable_const (List.replicate d.natAbs true)).pairEncode
      (polyTimeComputable_app polyTimeComputable_pairSndD polyTimeComputable_slot3))

private def encEntry (offset : ℕ) (v : ℤ) : List Bool :=
  pairEncode (List.replicate offset true)
    (pairEncode (List.replicate v.toNat true) (List.replicate (-v).toNat true))

private def encRow {n : ℕ} (k : ℕ) (V : Fin n → ℤ) : List Bool :=
  encWords (List.ofFn fun i => encEntry (k * i.val) (V i))

/-- The difference of the two emitted lengths is the signed product.
**Proof sketch.** The sign of the multiplier selects which coefficient
part to read. The two parts differ by the coefficient itself. -/
private lemma contribution_diff (d v : ℤ) (offset : ℕ) (r : List Bool) :
    let s := pairEncode r (encEntry offset v)
    ((contribution d s).length : ℤ) - (contribution (-d) s).length = v * d := by
  simp only [contribution, encEntry, pairSndD_pairEncode, pairFstD_pairEncode,
    length_mulU, List.length_replicate, Int.natAbs_neg]
  have hv : (v.toNat : ℤ) - (-v).toNat = v := by omega
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · simp only [if_neg hd.not_ge, if_pos (neg_nonneg.mpr hd.le), List.length_replicate,
      Nat.cast_mul, Int.natCast_natAbs, abs_of_neg hd]
    linarith only [congrArg (· * d) hv]
  · simp
  · simp only [if_pos hd.le, if_neg (not_le.mpr (neg_lt_zero.mpr hd)), List.length_replicate,
      Nat.cast_mul, Int.natCast_natAbs, abs_of_pos hd]
    linarith only [congrArg (· * d) hv]

private def total {k : ℕ} (z : BoolCube k → ℤ) (w : List Bool) : List Bool :=
  flattenWords (mapW (fun s => contribution (z (block s)) s) w)

private lemma total_poly {k : ℕ} (z : BoolCube k → ℤ) : PolyTimeComputable (total z) :=
  map_emit (fixed_choice block block_bit (fun v => contribution (z v))
    (fun v => contribution_poly (z v)))

private lemma total_length {n k : ℕ} (z : BoolCube k → ℤ) (V : Fin n → ℤ) (r : List Bool) :
    (total z (pairEncode r (encRow k V))).length =
      ∑ i, (contribution (z (fun j => r.getD (j.val + k * i.val) false))
        (pairEncode r (encEntry (k * i.val) (V i)))).length := by
  have hblock (i : Fin n) :
      block (pairEncode r (encEntry (k * i.val) (V i))) =
        fun j : Fin k => r.getD (j.val + k * i.val) false := by
    funext j
    simp only [block, encEntry, pairFstD_pairEncode, pairSndD_pairEncode, List.length_replicate]
  unfold total encRow
  rw [mapW_pairEncode, decWords_encWords, flatten_encWords, List.length_flatten,
    List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [Function.comp_apply]
  rw [hblock]

/-- Compare the two unary totals for one row. -/
private def vote {k : ℕ} (z : BoolCube k → ℤ) (s : List Bool) : List Bool :=
  [decide ((total (-z) s).length ≤ (total z s).length)]

private lemma vote_poly {k : ℕ} (z : BoolCube k → ℤ) : PolyTimeComputable (vote z) := by
  have h := polyTimeComputable_lenLe.comp ((total_poly z).pairEncode (total_poly (-z)))
  simpa only [Function.comp_def, pairFstD_pairEncode, pairSndD_pairEncode, vote] using h

/-- A row vote is the sign of the dot product.
**Proof sketch.** Subtract the two totals term by term. Their difference
is the sum of signed products, so comparing them tests its sign. -/
private lemma vote_eq {n k : ℕ} (z : BoolCube k → ℤ) (V : Fin n → Fin n → ℤ)
    (r : List Bool) (v : Fin n) :
    vote z (pairEncode r (encRow k (V v))) = [integerCut z V r v] := by
  let s := pairEncode r (encRow k (V v))
  have h : ((total z s).length : ℤ) - (total (-z) s).length =
      ∑ i, V v i * z (fun j => r.getD (j.val + k * i.val) false) := by
    dsimp only [s]
    rw [total_length, total_length, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => contribution_diff
      (z (fun j => r.getD (j.val + k * i.val) false)) (V v i) (k * i.val) r
  rw [vote, integerCut_eq, ← h]
  simp [s]

/-- Encode the matrix as unary signed entries in row order. Each entry
carries the starting offset of the corresponding random block. -/
def encode {n : ℕ} (k : ℕ) (V : Fin n → Fin n → ℤ) : List Bool :=
  encWords (List.ofFn fun v => encRow k (V v))

/-- The matrix word records each position and the two parts of each coefficient. -/
lemma encode_eq {n : ℕ} (k : ℕ) (V : Fin n → Fin n → ℤ) :
    encode k V = encWords (List.ofFn fun v => encWords (List.ofFn fun i =>
      pairEncode (List.replicate (k * i.val) true)
        (pairEncode (List.replicate (V v i).toNat true)
          (List.replicate (-(V v i)).toNat true)))) := rfl

/-- Every fixed integer direction table gives a polynomial-time transducer
from a paired random tape and encoded matrix to the cut bits in vertex order.
[OD14, (11.34), integer implementation in the model of AB09, Def. 1.3]

**Proof sketch.** Read each block by its encoded offset and use a fixed
decision tree for the table. Compute the positive and negative contributions
in unary and compare their total lengths. Map this vote over the rows, then
strip the list framing to produce the raw output bits. -/
theorem exists_rounding_machine {k : ℕ} (z : BoolCube k → ℤ) :
    ∃ R : List Bool → List Bool, PolyTimeComputable R ∧
      ∀ {n : ℕ} (V : Fin n → Fin n → ℤ) (r : List Bool),
        R (pairEncode r (encode k V)) = List.ofFn (integerCut z V r) := by
  refine ⟨_, map_emit (vote_poly z), ?_⟩
  intro n V r
  rw [encode, mapW_pairEncode, decWords_encWords, flatten_encWords, List.map_ofFn]
  simp only [Function.comp_def, vote_eq]
  have h := List.map_ofFn (integerCut z V r) (fun b => [b])
  simp only [Function.comp_def] at h
  rw [← h]
  generalize List.ofFn (integerCut z V r) = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.flatten_cons, ih, List.singleton_append]

end IntegerRounding

end BooleanAnalysis.GaussianSpace.MaxCut
