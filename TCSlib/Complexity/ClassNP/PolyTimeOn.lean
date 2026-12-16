/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.Complexity.ClassNP.PolyTimeBlockLoop
import TCSlib.Complexity.TuringMachine.Build.WordTests

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Polynomial-time computations on a family of encoded inputs

## Main definitions

* `Complexity.PolyTimeOn src f` says one total polynomial-time machine computes
  the words f i from the words src i. The index type need not have an encoding.

## Main results

Pairing, branching and concatenation lift to families. The existing bounded
emission loop gives a scan rule for computations that consume an input word.

## References

* [AB09] S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, §2.2.
-/

namespace Complexity

open Turing

variable {I J : Type} {s f g : I → List Bool}

/-- One polynomial-time function maps every source word to its prescribed
output. Outside the source range its output is unrestricted. [AB09, §2.2] -/
def PolyTimeOn (src out : I → List Bool) : Prop :=
  ∃ F, PolyTimeComputable F ∧ ∀ i, F (src i) = out i

/-- A computation on a family is witnessed by a total polynomial-time function
agreeing at every index. -/
theorem polyTimeOn_iff : PolyTimeOn s f ↔
    ∃ F, PolyTimeComputable F ∧ ∀ i, F (s i) = f i := Iff.rfl

namespace PolyTimeOn

/-- A word is computable from itself. -/
theorem refl (s : I → List Bool) : PolyTimeOn s s :=
  ⟨id, polyTimeComputable_id, fun _ => rfl⟩

/-- A constant word is computable on any input family. -/
theorem const (s : I → List Bool) (w : List Bool) : PolyTimeOn s (fun _ => w) :=
  ⟨_, polyTimeComputable_const w, fun _ => rfl⟩

/-- Equal specifications have the same implementation. -/
theorem congr (h : PolyTimeOn s f) (he : ∀ i, f i = g i) : PolyTimeOn s g :=
  funext he ▸ h

/-- Restrict a computation to a reindexed family of inputs. -/
theorem reindex (h : PolyTimeOn s f) (a : J → I) :
    PolyTimeOn (fun j => s (a j)) (fun j => f (a j)) := by
  obtain ⟨F, hf, he⟩ := h
  exact ⟨F, hf, fun j => he (a j)⟩

/-- Compose the machines witnessing two successive computations. -/
theorem trans (h : PolyTimeOn s f) (k : PolyTimeOn f g) : PolyTimeOn s g := by
  obtain ⟨F, hf, he⟩ := h
  obtain ⟨G, hg, hk⟩ := k
  exact ⟨G ∘ F, hg.comp hf, fun i => by simp only [Function.comp_apply, he, hk]⟩

/-- Apply a polynomial-time function to the output. -/
theorem map (h : PolyTimeOn s f) {F : List Bool → List Bool} (hF : PolyTimeComputable F) :
    PolyTimeOn s (fun i => F (f i)) := h.trans ⟨F, hF, fun _ => rfl⟩

/-- Concatenate computed words. -/
theorem append (h : PolyTimeOn s f) (k : PolyTimeOn s g) :
    PolyTimeOn s (fun i => f i ++ g i) := by
  obtain ⟨F, hf, he⟩ := h
  obtain ⟨G, hg, hk⟩ := k
  exact ⟨_, hf.append hg, fun i => by rw [he, hk]⟩

/-- Pair computed words using the machine library's encoding. -/
theorem pair (h : PolyTimeOn s f) (k : PolyTimeOn s g) :
    PolyTimeOn s (fun i => pairEncode (f i) (g i)) := by
  obtain ⟨F, hf, he⟩ := h
  obtain ⟨G, hg, hk⟩ := k
  exact ⟨_, hf.pairEncode hg, fun i => by rw [he, hk]⟩

/-- Read the first component of an encoded pair. -/
theorem fst (h : PolyTimeOn s (fun i => pairEncode (f i) (g i))) : PolyTimeOn s f :=
  (h.map polyTimeComputable_pairFstD).congr fun _ => pairFstD_pairEncode _ _

/-- Read the second component of an encoded pair. -/
theorem snd (h : PolyTimeOn s (fun i => pairEncode (f i) (g i))) : PolyTimeOn s g :=
  (h.map polyTimeComputable_pairSndD).congr fun _ => pairSndD_pairEncode _ _

/-- A computed bit can select either of two computed words. -/
theorem branch {p : I → Bool} (b : PolyTimeOn s (fun i => [p i]))
    (h : PolyTimeOn s f) (k : PolyTimeOn s g) :
    PolyTimeOn s (fun i => if p i then f i else g i) := by
  obtain ⟨B, hb, eb⟩ := b
  obtain ⟨F, hf, ef⟩ := h
  obtain ⟨G, hg, eg⟩ := k
  exact ⟨_, polyTimeComputable_ite (polyTimeComputable_headD.comp hb) hf hg,
    fun i => by simp [eb, ef, eg]⟩

/-- Test whether one computed word is no longer than the other. -/
theorem lenLe (h : PolyTimeOn s f) (k : PolyTimeOn s g) :
    PolyTimeOn s (fun i => [decide ((f i).length ≤ (g i).length)]) :=
  ((k.pair h).map polyTimeComputable_lenLe).congr fun i => by simp

/-- Test equality of computed lengths. -/
theorem lenEq (h : PolyTimeOn s f) (k : PolyTimeOn s g) :
    PolyTimeOn s (fun i => [decide ((f i).length = (g i).length)]) :=
  ((h.pair k).map polyTimeComputable_lenEq).congr fun i => by simp

/-- A branch need only compute its output on indices that reach that branch. -/
theorem casesOn {p : I → Bool} (b : PolyTimeOn s (fun i => [p i]))
    (ht : PolyTimeOn (fun i : {i // p i} => s i) (fun i => f i))
    (hf : PolyTimeOn (fun i : {i // p i = false} => s i) (fun i => f i)) :
    PolyTimeOn s f := by
  obtain ⟨T, hT, et⟩ := ht
  obtain ⟨F, hF, ef⟩ := hf
  apply (b.branch ((refl s).map hT) ((refl s).map hF)).congr
  intro i
  split
  · next hi => exact et ⟨i, hi⟩
  · next hi => exact ef ⟨i, by simpa using hi⟩

/-- A polynomial-time step that shortens words on a family can be made
nonexpanding everywhere, by rejecting overlong results. -/
private lemma guard_step (h : PolyTimeOn s f) (hl : ∀ i, (f i).length ≤ (s i).length) :
    ∃ F, PolyTimeComputable F ∧ (∀ i, F (s i) = f i) ∧
      ∀ w : List Bool, (F w).length ≤ w.length := by
  obtain ⟨F, hf, he⟩ := h
  have test : PolyTimeComputable (fun w => [decide ((F w).length ≤ w.length)]) := by
    convert polyTimeComputable_lenLe.comp (polyTimeComputable_id.pairEncode hf) using 1
    funext w
    simp
  refine ⟨_, polyTimeComputable_ite test hf (polyTimeComputable_const []), ?_, ?_⟩
  · intro i
    simp [he, hl]
  · intro w
    simp only [decide_eq_true_eq]
    split <;> simp_all

/-- A scan with polynomial-time steps and emissions computes a polynomial-time
output if each unfinished step shortens the source. [AB09, §2.2]

**Proof sketch.** Guard the step by a length comparison, so every orbit stays
bounded even on malformed inputs. Use the bounded emission loop for one more
round than the input length. Induction on the fuel proves the concatenation
identity, including any padding rounds after the output is exhausted. -/
theorem scan (next : I → I) (hn : PolyTimeOn s (fun i => s (next i)))
    (he : PolyTimeOn s g) (hout : ∀ i, f i = g i ++ f (next i))
    (hl : ∀ i, (s (next i)).length ≤ (s i).length)
    (hdec : ∀ i, f i ≠ [] → (s (next i)).length < (s i).length) :
    PolyTimeOn s f := by
  obtain ⟨F, hf, hF, hlen⟩ := guard_step hn hl
  obtain ⟨E, he, hE⟩ := he
  have orbit (w : List Bool) (n : ℕ) : (F^[n] w).length ≤ 1 * (w.length + 1) ^ 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hlen _).trans ih
  have emit (n : ℕ) (i : I) (hn : f i ≠ [] → (s i).length < n) :
      (List.range n).flatMap (fun j => E (F^[j] (s i))) = f i := by
    induction n generalizing i with
    | zero =>
      have hi : f i = [] := by_contra fun h => (Nat.not_lt_zero _) (hn h)
      simp [hi]
    | succ n ih =>
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, hout i]
      simp only [Function.iterate_zero_apply, Function.iterate_succ_apply, hF, hE]
      congr 1
      apply ih
      intro h
      have hne : f i ≠ [] := by rw [hout]; simp [h]
      exact lt_of_lt_of_le (hdec i hne) (Nat.le_of_lt_succ (hn hne))
  refine ⟨_, polyTimeComputable_emitIter hf he 1 1 1 1 orbit, fun i => emit _ i ?_⟩
  intro _
  simp only [one_mul, pow_one]
  omega

/-- A unary number is computable when it is the length of a computed word. -/
theorem unary (h : PolyTimeOn s f) :
    PolyTimeOn s (fun i => List.replicate (f i).length true) :=
  h.map polyTimeComputable_unary

/-- Drop as many bits as there are symbols in another computed word. -/
theorem drop (h : PolyTimeOn s f) (k : PolyTimeOn s g) :
    PolyTimeOn s (fun i => (f i).drop (g i).length) :=
  ((k.pair h).map polyTimeComputable_dropPrefixByLength).congr fun i => by
    rw [PrefixByLength.drop.eq_def, pairFstD_pairEncode, pairSndD_pairEncode]

/-- Concatenate a fixed finite list of computations. -/
theorem fixed {α : Type} (xs : List α) (w : I → α → List Bool)
    (h : ∀ a, PolyTimeOn s (fun i => w i a)) :
    PolyTimeOn s (fun i => xs.flatMap (w i)) := by
  induction xs with
  | nil => exact const s []
  | cons a xs ih => exact (h a).append ih

/-- Compute a constant multiple of a word length in unary. -/
theorem scale (h : PolyTimeOn s f) (k : ℕ) :
    PolyTimeOn s (fun i => List.replicate (k * (f i).length) true) := by
  induction k with
  | zero => simpa using const s []
  | succ k ih => exact (ih.append h.unary).congr fun i => by simp [Nat.succ_mul]

/-- A finite decision table on a computed word can return an arbitrary word
on every key in the table. [AB09, §2.2]

**Proof sketch.** Test equality to each constant key using the library's
fixed-word machine, stopping at the first match. -/
theorem lookup (h : PolyTimeOn s f) (table : List (List Bool))
    (hit : ∀ i, f i ∈ table) (value : List Bool → List Bool) :
    PolyTimeOn s (fun i => value (f i)) := by
  induction table generalizing I with
  | nil =>
    exact (const s []).congr fun i => by simpa using hit i
  | cons w ws ih =>
    have test := h.map (polyTimeComputable_of_linear (FinTM.computesFunInTime_decideEq w))
    apply casesOn test
    · apply (const _ (value w)).congr
      intro i
      rw [of_decide_eq_true i.property]
    · apply ih (h.reindex Subtype.val)
      intro i
      exact (List.mem_cons.mp (hit i)).resolve_left (of_decide_eq_false i.property)

/-- Emit a computed word once per complete block of a given positive length
in a computed buffer. The final incomplete block is ignored. [AB09, §2.2]

**Proof sketch.** Pair the original source with the buffer and repeatedly drop
one block. Emit only while a complete block remains. The number of emissions
satisfies the recursion for natural-number division. -/
private theorem repeatDiv_pos (h : PolyTimeOn s f) (hn : PolyTimeOn s g)
    {d : I → List Bool} (hd : PolyTimeOn s d) (hp : ∀ i, 0 < (d i).length) :
    PolyTimeOn s (fun i => (List.replicate ((g i).length / (d i).length) (f i)).flatten) := by
  let src (p : I × List Bool) := pairEncode (s p.1) p.2
  let next (p : I × List Bool) := (p.1, p.2.drop (d p.1).length)
  let out (p : I × List Bool) :=
    (List.replicate (p.2.length / (d p.1).length) (f p.1)).flatten
  have left : PolyTimeOn src (fun p => s p.1) := (refl src).fst
  have right : PolyTimeOn src Prod.snd := (refl src).snd
  have block := left.trans (hd.reindex Prod.fst)
  have step : PolyTimeOn src (fun p => src (next p)) := left.pair (right.drop block)
  have emit := (block.lenLe right).branch (left.trans (h.reindex Prod.fst)) (const src [])
  have run : PolyTimeOn src out := by
    apply scan next step emit
    · rintro ⟨i, w⟩
      simp only [out, next, List.length_drop, decide_eq_true_eq]
      split
      · next hle => rw [Nat.div_eq_sub_div (hp i) hle, List.replicate_succ, List.flatten_cons]
      · next hlt =>
        have lt := Nat.lt_of_not_ge hlt
        simp [Nat.div_eq_of_lt lt, Nat.sub_eq_zero_of_le lt.le]
    · intro p
      simp [src, next, length_pairEncode]
    · rintro ⟨i, w⟩ hne
      have hw : 0 < w.length := by
        cases w with
        | nil => simp [out] at hne
        | cons => simp
      simp only [src, next, length_pairEncode, List.length_drop]
      have := hp i
      omega
  exact ((refl s).pair hn).trans (run.reindex (fun i => (i, g i)))

/-- Emit the quotient number of copies of a computed block, including the
zero-divisor case of natural division. -/
theorem repeatDiv (h : PolyTimeOn s f) (hn : PolyTimeOn s g)
    {d : I → List Bool} (hd : PolyTimeOn s d) :
    PolyTimeOn s (fun i => (List.replicate ((g i).length / (d i).length) (f i)).flatten) := by
  apply casesOn ((const s []).lenEq hd)
  · apply (const _ []).congr
    intro i
    have hz := (of_decide_eq_true i.property).symm
    simp [hz]
  · apply repeatDiv_pos (h.reindex Subtype.val) (hn.reindex Subtype.val) (hd.reindex Subtype.val)
    exact fun i => Nat.pos_of_ne_zero (Ne.symm (of_decide_eq_false i.property))

/-- Remove a known suffix by computing the length difference and taking
a prefix of that length. -/
theorem strip (h : PolyTimeOn s (fun i => f i ++ g i)) (hg : PolyTimeOn s g) :
    PolyTimeOn s f := by
  apply (((h.drop hg).pair h).map polyTimeComputable_takePrefixByLength).congr
  intro i
  rw [PrefixByLength.take.eq_def, pairFstD_pairEncode, pairSndD_pairEncode]
  simp

end PolyTimeOn

end Complexity
