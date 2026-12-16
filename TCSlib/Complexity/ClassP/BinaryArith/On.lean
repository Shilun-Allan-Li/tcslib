/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.Complexity.ClassNP.PolyTimeOn
import TCSlib.Complexity.ClassP.BinaryArith.Loops

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Binary arithmetic and counted loops on encoded families

## Main definitions

No new model. A family of inputs and outputs is related by `PolyTimeOn`
when a single total polynomial-time machine maps inputs to outputs.

## Main results

The counted loop, table lookup, and list map lift to families. In the
counted loop a computed word bounds state lengths on the specified inputs.
The guard from the binary arithmetic library also bounds malformed runs.

## References

* [AB09] S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, §2.2, polynomial-time computation.
-/

namespace Complexity.PolyTimeOn

open Turing BinArith

variable {I : Type} {s : I → List Bool} {n m : I → ℕ}

/-- Unary lengths can be added by concatenation. -/
theorem addU (a : PolyTimeOn s (fun i => List.replicate (n i) true))
    (b : PolyTimeOn s (fun i => List.replicate (m i) true)) :
    PolyTimeOn s (fun i => List.replicate (n i + m i) true) :=
  (a.append b).congr fun i => by rw [List.replicate_add]

/-- Multiply two unary numbers by the binary arithmetic library's unary multiplier. -/
theorem mulU (a : PolyTimeOn s (fun i => List.replicate (n i) true))
    (b : PolyTimeOn s (fun i => List.replicate (m i) true)) :
    PolyTimeOn s (fun i => List.replicate (n i * m i) true) := by
  exact ((a.pair b).map polyTimeComputable_mulU).unary.congr fun i => by
    rw [length_mulU, List.length_replicate, List.length_replicate]

/-- The existing guarded payload update is polynomial-time. -/
private lemma guard_poly {g : List Bool → List Bool} (hg : PolyTimeComputable g) :
    PolyTimeComputable (guardNxt g []) := by
  have hgs := polyTimeComputable_app hg polyTimeComputable_pairSndD
  have ht := polyTimeComputable_lenLe.comp (polyTimeComputable_pairFstD.pairEncode hgs)
  simpa only [guardNxt.eq_def, Function.comp_def, pairFstD_pairEncode, pairSndD_pairEncode,
    decide_eq_true_eq] using polyTimeComputable_pairFstD.pairEncode
      (polyTimeComputable_ite ht hgs polyTimeComputable_pairSndD)

/-- Iterating the guarded update preserves a linear bound, even off the input family.
**Proof sketch.** The first slot is fixed. The second either remains
unchanged or is replaced by a word no longer than the first. -/
private lemma guard_bound (g : List Bool → List Bool) (c d : List Bool) (j : ℕ)
    (_ : j ≤ c.length) :
    ((guardNxt g [])^[j] d).length ≤ 4 * ((pairEncode c d).length + 1) ^ 1 := by
  let F := guardNxt g []
  have hslots (a : ℕ) : (pairFstD (F^[a] d)).length ≤ d.length ∧
      (pairSndD (F^[a] d)).length ≤ d.length := by
    induction a with
    | zero => exact ⟨length_pairFstD_le _, length_pairSndD_le _⟩
    | succ a ha =>
      rw [Function.iterate_succ_apply']
      simp only [F, guardNxt.eq_def, pairFstD_pairEncode, pairSndD_pairEncode] at *
      split <;> omega
  rw [length_pairEncode, pow_one]
  cases j with
  | zero => simp; omega
  | succ a =>
    have ha := hslots a
    rw [Function.iterate_succ_apply', guardNxt.eq_def, length_pairEncode]
    dsimp only [F] at ha
    split <;> omega

/-- Iterate an encoded family of states using a unary count and a computed
size bound. The next-state machine needs to work only on the actual states
before termination. [AB09, §2.2]

**Proof sketch.** Use the counted loop with its guarded update. Each
specified iterate passes the guard because the bound word is long enough.
On all other inputs the guard still ensures a linear size bound. -/
theorem iterate {T : I → ℕ} {cap : I → List Bool} (X : I → ℕ → List Bool)
    (ht : PolyTimeOn s (fun i => List.replicate (T i) true))
    (hc : PolyTimeOn s cap) (hi : PolyTimeOn s (fun i => X i 0))
    (hs : PolyTimeOn (fun a : (i : I) × Fin (T i) => X a.1 a.2.val)
      (fun a => X a.1 (a.2.val + 1)))
    (hb : ∀ i j, j ≤ T i → (X i j).length ≤ (cap i).length) :
    PolyTimeOn s (fun i => X i (T i)) := by
  obtain ⟨g, hg, he⟩ := hs
  have hf := polyTimeComputable_forLoop (guard_poly hg) 4 1 (guard_bound g)
  have hiter (i : I) (j : ℕ) (hj : j ≤ T i) :
      (guardNxt g [])^[j] (pairEncode (cap i) (X i 0)) = pairEncode (cap i) (X i j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hnext : g (X i j) = X i (j + 1) := he ⟨i, j, hj⟩
      rw [Function.iterate_succ_apply', ih (by omega), guardNxt.eq_def,
        pairFstD_pairEncode, pairSndD_pairEncode, hnext, if_pos (hb _ _ hj)]
  refine ((((ht.pair (hc.pair hi)).map hf).map polyTimeComputable_pairSndD).map
    polyTimeComputable_pairSndD).congr fun i => ?_
  rw [forLoop_pairEncode, List.length_replicate, pairSndD_pairEncode,
    hiter i _ le_rfl, pairSndD_pairEncode]

/-- Index an encoded list of fixed family length by a unary word. -/
theorem get {f : (i : I) → Fin (n i) → List Bool} {j : (i : I) → Fin (n i)}
    (hf : PolyTimeOn s (fun i => encWords (List.ofFn (f i))))
    (hj : PolyTimeOn s (fun i => List.replicate (j i).val true)) :
    PolyTimeOn s (fun i => f i (j i)) := by
  refine ((hj.pair hf).map polyTimeComputable_getW).congr fun i => ?_
  rw [getW_pairEncode, List.length_replicate]
  simp [List.getD_eq_getElem?_getD]

/-- Compute the list of unary indices below a given unary bound.
**Proof sketch.** Append the current word count at each iteration. The
encoded list uses at most 2n(n+1) bits. -/
theorem indices (hn : PolyTimeOn s (fun i => List.replicate (n i) true)) :
    PolyTimeOn s (fun i => encWords (List.ofFn fun j : Fin (n i) =>
      List.replicate j.val true)) := by
  let L := fun a => List.ofFn fun j : Fin a => List.replicate j.val true
  have hcap := hn.mulU ((hn.addU (const s (List.replicate 1 true))).addU (hn.addU (const s (List.replicate 1 true))))
  refine iterate (fun _ a => encWords (L a)) hn hcap (const s []) ?_ ?_
  · let w := fun a : (i : I) × Fin (n i) => encWords (L a.2.val)
    have hw := refl w
    refine (hw.append ((hw.map polyTimeComputable_countW).pair (const w []))).congr ?_
    rintro ⟨i, j⟩
    simp only [w, countW_eq, decWords_encWords, L, List.length_ofFn]
    rw [List.ofFn_succ', List.concat_eq_append, encWords_append_singleton]
    rfl
  · intro i j hj
    rw [List.length_replicate]
    refine (length_encWords_le _ (n i) ?_).trans ?_
    · simp only [L, List.mem_ofFn]
      rintro w ⟨l, rfl⟩
      rw [List.length_replicate]
      omega
    · simp only [L, List.length_ofFn]
      nlinarith

/-- Tabulate a polynomial-time function of an input and an index over a
computed unary range. The values may depend on the index type.
[AB09, §2.2]
**Proof sketch.** Generate the encoded indices and apply the library's
list-map transducer with the original input as read-only context. -/
theorem tabulate {f : (i : I) → Fin (n i) → List Bool}
    (hn : PolyTimeOn s (fun i => List.replicate (n i) true))
    (hf : PolyTimeOn (fun a : (i : I) × Fin (n i) =>
      pairEncode (s a.1) (List.replicate a.2.val true)) (fun a => f a.1 a.2)) :
    PolyTimeOn s (fun i => encWords (List.ofFn (f i))) := by
  obtain ⟨F, hF, he⟩ := hf
  refine (((refl s).pair hn.indices).map (polyTimeComputable_mapW hF)).congr fun i => ?_
  rw [mapW_pairEncode, decWords_encWords, List.map_ofFn]
  congr 2
  exact funext fun j => he ⟨i, j⟩


/-- A counted loop can keep the original input and the current unary index
beside a state whose size is bounded by a computed word.
**Proof sketch.** Add the context and counter to both the state and
the bound, run the guarded iteration, then project out the payload. -/
theorem iterateCtx {T : I → ℕ} {cap : I → List Bool} (X : I → ℕ → List Bool)
    (ht : PolyTimeOn s (fun i => List.replicate (T i) true))
    (hc : PolyTimeOn s cap) (hi : PolyTimeOn s (fun i => X i 0))
    (hs : PolyTimeOn (fun a : (i : I) × Fin (T i) =>
      pairEncode (s a.1) (pairEncode (List.replicate a.2.val true) (X a.1 a.2.val)))
      (fun a => X a.1 (a.2.val + 1)))
    (hb : ∀ i j, j ≤ T i → (X i j).length ≤ (cap i).length) :
    PolyTimeOn s (fun i => X i (T i)) := by
  let Y := fun i j => pairEncode (s i) (pairEncode (List.replicate j true) (X i j))
  have h : PolyTimeOn s (fun i => Y i (T i)) := by
    refine iterate Y ht ((refl s).pair (ht.pair hc))
      ((refl s).pair ((const s []).pair hi)) ?_ ?_
    · let w := fun a : (i : I) × Fin (T i) =>
        pairEncode (s a.1) (pairEncode (List.replicate a.2.val true) (X a.1 a.2.val))
      have hw := refl w
      dsimp only [w] at hw
      exact (hw.fst.pair (((const _ [true]).append hw.snd.fst).pair hs)).congr
        fun a => by simp only [Y, List.replicate_succ, List.singleton_append]
    · intro i j hj
      simp only [Y, length_pairEncode, List.length_replicate]
      have := hb i j hj
      omega
  dsimp only [Y] at h
  exact h.snd.snd

open LogProg

/-- Addition on canonical binary integers. -/
theorem addB (a : PolyTimeOn s (fun i => (n i).bits))
    (b : PolyTimeOn s (fun i => (m i).bits)) :
    PolyTimeOn s (fun i => (n i + m i).bits) :=
  ((a.pair b).map polyTimeComputable_add).congr fun i => by
    simp only [BinArith.add.eq_def, pairFstD_pairEncode, pairSndD_pairEncode, bitsVal_bits]

/-- Truncated subtraction on canonical binary integers. -/
theorem subB (a : PolyTimeOn s (fun i => (n i).bits))
    (b : PolyTimeOn s (fun i => (m i).bits)) :
    PolyTimeOn s (fun i => (n i - m i).bits) :=
  ((a.pair b).map polyTimeComputable_sub).congr fun i => by
    simp only [BinArith.sub.eq_def, pairFstD_pairEncode, pairSndD_pairEncode, bitsVal_bits]

/-- Multiplication on canonical binary integers. -/
theorem mulB (a : PolyTimeOn s (fun i => (n i).bits))
    (b : PolyTimeOn s (fun i => (m i).bits)) :
    PolyTimeOn s (fun i => (n i * m i).bits) :=
  ((a.pair b).map polyTimeComputable_mul).congr fun i => by
    simp only [BinArith.mul.eq_def, pairFstD_pairEncode, pairSndD_pairEncode, bitsVal_bits]

/-- Quotient on canonical binary integers. -/
theorem divB (a : PolyTimeOn s (fun i => (n i).bits))
    (b : PolyTimeOn s (fun i => (m i).bits)) :
    PolyTimeOn s (fun i => (n i / m i).bits) :=
  ((a.pair b).map polyTimeComputable_div).congr fun i => by
    simp only [BinArith.div.eq_def, pairFstD_pairEncode, pairSndD_pairEncode, bitsVal_bits]

/-- Comparison on canonical binary integers. -/
theorem ltB (a : PolyTimeOn s (fun i => (n i).bits))
    (b : PolyTimeOn s (fun i => (m i).bits)) :
    PolyTimeOn s (fun i => [decide (n i < m i)]) :=
  ((a.pair b).map polyTimeComputable_lt).congr fun i => by
    simp only [BinArith.lt.eq_def, pairFstD_pairEncode, pairSndD_pairEncode, bitsVal_bits]

/-- Convert a unary number to binary by incrementing a binary counter. -/
theorem toBits (a : PolyTimeOn s (fun i => List.replicate (n i) true)) :
    PolyTimeOn s (fun i => (n i).bits) := by
  refine iterate (fun _ j => j.bits) a a (const _ (Nat.bits 0)) ?_ ?_
  · exact (refl _).addB (const _ (Nat.bits 1))
  · intro i j hj
    rw [List.length_replicate]
    exact length_bits_le (lt_of_le_of_lt hj (Nat.lt_two_pow_self))

/-- Convert a binary output to unary given an independently computed
unary upper bound. [AB09, §2.2]
**Proof sketch.** Run the counter up to the bound, appending a symbol
exactly at the indices below the target number. -/
theorem toUnary (a : PolyTimeOn s (fun i => (n i).bits))
    (b : PolyTimeOn s (fun i => List.replicate (m i) true)) (hle : ∀ i, n i ≤ m i) :
    PolyTimeOn s (fun i => List.replicate (n i) true) := by
  let X := fun (i : I) j => List.replicate (min j (n i)) true
  suffices PolyTimeOn s (fun i => X i (m i)) from
    this.congr fun i => by simp only [X, min_eq_right (hle i)]
  refine iterateCtx X b b ((const s []).congr fun i => by simp [X]) ?_ ?_
  · let w := fun u : (i : I) × Fin (m i) => pairEncode (s u.1)
      (pairEncode (List.replicate u.2.val true) (X u.1 u.2.val))
    have hw := refl w
    dsimp only [w] at hw
    have ht := hw.snd.fst.toBits.ltB (hw.fst.trans (a.reindex Sigma.fst))
    refine (ht.branch ((const w [true]).append hw.snd.snd) hw.snd.snd).congr ?_
    rintro ⟨i, j⟩
    by_cases h : j.val < n i
    · simp [X, h, min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h), List.replicate_succ]
    · simp [X, h, min_eq_right (le_of_not_gt h), min_eq_right (show n i ≤ j.val + 1 by omega)]
  · intro i j hj
    simp only [X, List.length_replicate]
    exact (min_le_left _ _).trans hj

end Complexity.PolyTimeOn
