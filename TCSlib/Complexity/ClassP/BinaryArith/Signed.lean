/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.Complexity.ClassP.BinaryArith.On

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Signed binary arithmetic on encoded families

## Main definitions

The word for an integer pairs the binary encodings of its nonnegative
and negative parts, using canonical natural number words throughout.

## Main results

The representation supports polynomial-time arithmetic, comparison,
and conversion of bounded magnitudes to unary.

## References

* [AB09] S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, §2.2, polynomial-time computation.
-/

namespace Complexity

open Turing

/-- A signed word pairs the bits of the positive and negative parts. -/
def signedWord (x : ℤ) : List Bool :=
  pairEncode x.toNat.bits (-x).toNat.bits

/-- The two fields of a signed word are the two canonical binary magnitudes. -/
lemma signedWord_eq (x : ℤ) :
    signedWord x = pairEncode x.toNat.bits (-x).toNat.bits := rfl

/-- The signed encoding uses at most 3k+2 bits for a k-bit magnitude. -/
lemma length_signedWord {x : ℤ} {k : ℕ} (hx : x.natAbs < 2 ^ k) :
    (signedWord x).length ≤ 3 * k + 2 := by
  rw [signedWord_eq, length_pairEncode]
  have hp := LogProg.length_bits_le (show x.toNat < 2 ^ k by omega)
  have hn := LogProg.length_bits_le (show (-x).toNat < 2 ^ k by omega)
  omega

namespace PolyTimeOn

variable {I : Type} {s : I → List Bool} {x y : I → ℤ} {u v : I → ℕ}

/-- Read the nonnegative part. -/
theorem posZ (h : PolyTimeOn s (fun i => signedWord (x i))) :
    PolyTimeOn s (fun i => (x i).toNat.bits) := by
  simp only [signedWord_eq] at h
  exact h.fst

/-- Read the magnitude of the negative part. -/
theorem negPartZ (h : PolyTimeOn s (fun i => signedWord (x i))) :
    PolyTimeOn s (fun i => (-(x i)).toNat.bits) := by
  simp only [signedWord_eq] at h
  exact h.snd

/-- Canonicalize a difference of two natural numbers. -/
theorem diffZ (a : PolyTimeOn s (fun i => (u i).bits))
    (b : PolyTimeOn s (fun i => (v i).bits)) :
    PolyTimeOn s (fun i => signedWord ((u i : ℤ) - v i)) := by
  refine ((a.subB b).pair (b.subB a)).congr fun i => ?_
  rw [signedWord_eq, show ((u i : ℤ) - v i).toNat = u i - v i by omega,
    show (-((u i : ℤ) - v i)).toNat = v i - u i by omega]

/-- Convert a binary natural number to a signed word. -/
theorem natZ (a : PolyTimeOn s (fun i => (u i).bits)) :
    PolyTimeOn s (fun i => signedWord (u i)) :=
  (a.diffZ (const s (Nat.bits 0))).congr fun i => by simp

/-- Negate an encoded integer. -/
theorem negZ (a : PolyTimeOn s (fun i => signedWord (x i))) :
    PolyTimeOn s (fun i => signedWord (-x i)) :=
  (a.negPartZ.pair a.posZ).congr fun i => by rw [signedWord_eq, neg_neg]

/-- Add signed binary integers and normalize the result. -/
theorem addZ (a : PolyTimeOn s (fun i => signedWord (x i)))
    (b : PolyTimeOn s (fun i => signedWord (y i))) :
    PolyTimeOn s (fun i => signedWord (x i + y i)) := by
  refine ((a.posZ.addB b.posZ).diffZ (a.negPartZ.addB b.negPartZ)).congr fun i => ?_
  congr 1
  omega

/-- Subtract signed binary integers. -/
theorem subZ (a : PolyTimeOn s (fun i => signedWord (x i)))
    (b : PolyTimeOn s (fun i => signedWord (y i))) :
    PolyTimeOn s (fun i => signedWord (x i - y i)) :=
  (a.addZ b.negZ).congr fun i => by rw [sub_eq_add_neg]

/-- Multiply signed binary integers by distributing the two differences
and collecting products of equal and opposite signs. -/
theorem mulZ (a : PolyTimeOn s (fun i => signedWord (x i)))
    (b : PolyTimeOn s (fun i => signedWord (y i))) :
    PolyTimeOn s (fun i => signedWord (x i * y i)) := by
  have hp := (a.posZ.mulB b.posZ).addB (a.negPartZ.mulB b.negPartZ)
  have hn := (a.posZ.mulB b.negPartZ).addB (a.negPartZ.mulB b.posZ)
  refine (hp.diffZ hn).congr fun i => ?_
  congr 1
  push_cast
  have h (z : ℤ) : (z.toNat : ℤ) - (-z).toNat = z := by omega
  calc
    _ = ((x i).toNat - ((-x i).toNat : ℤ)) * ((y i).toNat - ((-y i).toNat : ℤ)) := by ring
    _ = _ := by rw [h, h]

/-- Compare two signed words by the sign of their difference. -/
theorem ltZ (a : PolyTimeOn s (fun i => signedWord (x i)))
    (b : PolyTimeOn s (fun i => signedWord (y i))) :
    PolyTimeOn s (fun i => [decide (x i < y i)]) := by
  refine ((const s (Nat.bits 0)).ltB (b.subZ a).posZ).congr fun i => ?_
  simp

/-- Decode the absolute value as a binary natural number. -/
theorem absZ (a : PolyTimeOn s (fun i => signedWord (x i))) :
    PolyTimeOn s (fun i => (x i).natAbs.bits) :=
  (a.posZ.addB a.negPartZ).congr fun i => by
    rw [show (x i).toNat + (-x i).toNat = (x i).natAbs by omega]


open BinArith

private def partialSum {n : ℕ} (a : Fin n → ℤ) (j : ℕ) : ℤ :=
  ∑ i, if i.val < j then a i else 0

private lemma partialSum_succ {n : ℕ} (a : Fin n → ℤ) (j : Fin n) :
    partialSum a (j.val + 1) = partialSum a j.val + a j := by
  have he (i : Fin n) : (if i.val < j.val + 1 then a i else 0) =
      (if i.val < j.val then a i else 0) + (if i = j then a i else 0) := by
    split_ifs <;> simp_all <;> omega
  simp only [partialSum, he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

/-- A partial sum needs at most the total input magnitude length plus
one extra bit per summand.
**Proof sketch.** With L the length of the encoded magnitude list, each
summand has magnitude below 2^L. Use n < 2^n for their sum. -/
private lemma partialSum_bound {n : ℕ} (a : Fin n → ℤ) (j : ℕ) :
    (partialSum a j).natAbs <
      2 ^ (n + (encWords (List.ofFn fun i => (a i).natAbs.bits)).length) := by
  let L := encWords (List.ofFn fun i => (a i).natAbs.bits)
  have h (i : Fin n) : (a i).natAbs < 2 ^ L.length := by
    have hmem : (a i).natAbs.bits ∈ decWords L := by
      dsimp only [L]
      rw [decWords_encWords]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    have hl := length_le_of_mem_decWords hmem
    have hx := LogProg.bitsVal_lt_two_pow (a i).natAbs.bits
    rw [LogProg.bitsVal_bits] at hx
    exact hx.trans_le (Nat.pow_le_pow_right (by decide) hl)
  have ha : |partialSum a j| ≤ (n : ℤ) * 2 ^ L.length := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb (i : Fin n) (_ : i ∈ Finset.univ) :
        |if i.val < j then a i else 0| ≤ (2 : ℤ) ^ L.length := by
      split
      · rw [← Int.natCast_natAbs]
        exact_mod_cast (h i).le
      · simp
    simpa using Finset.sum_le_sum hb
  rw [pow_add]
  rw [← Int.natCast_natAbs] at ha
  have ht : (partialSum a j).natAbs ≤ n * 2 ^ L.length := by exact_mod_cast ha
  exact ht.trans_lt (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity))

/-- Sum a polynomial-time family of signed binary entries over an input-dependent
unary range. [AB09, §2.2]
**Proof sketch.** Tabulate the magnitudes to obtain a bound on the
accumulator size, then run a counted loop adding one entry at a time. -/
theorem sumZ {N : I → ℕ} {a : (i : I) → Fin (N i) → ℤ}
    (hn : PolyTimeOn s (fun i => List.replicate (N i) true))
    (ha : PolyTimeOn (fun u : (i : I) × Fin (N i) =>
      pairEncode (s u.1) (List.replicate u.2.val true))
      (fun u => signedWord (a u.1 u.2))) :
    PolyTimeOn s (fun i => signedWord (∑ j, a i j)) := by
  let X := fun i j => signedWord (partialSum (a i) j)
  have hl := hn.tabulate (f := fun i j => (a i j).natAbs.bits) ha.absZ
  have hc := ((hn.addU hl.unary).scale 3).addU (const s (List.replicate 2 true))
  suffices PolyTimeOn s (fun i => X i (N i)) from
    this.congr fun i => by simp [X, partialSum]
  refine iterateCtx X hn hc ((const s (signedWord 0)).congr fun i => by
    simp [X, partialSum]) ?_ ?_
  · let w := fun u : (i : I) × Fin (N i) => pairEncode (s u.1)
      (pairEncode (List.replicate u.2.val true) (X u.1 u.2.val))
    have hw := refl w
    dsimp only [w, X] at hw
    refine (hw.snd.snd.addZ ((hw.fst.pair hw.snd.fst).trans ha)).congr ?_
    exact fun u => congrArg signedWord (partialSum_succ _ u.2).symm
  · intro i j _
    simp only [List.length_replicate]
    exact length_signedWord (partialSum_bound _ _)


/-- Evaluate an indexed family at an index supplied in unary. -/
theorem atIndex {J : Type} {N : I → ℕ} {a : (i : I) → Fin (N i) → List Bool}
    {w : J → List Bool} {f : J → I} {j : (u : J) → Fin (N (f u))}
    (ha : PolyTimeOn (fun u : (i : I) × Fin (N i) =>
      pairEncode (s u.1) (List.replicate u.2.val true)) (fun u => a u.1 u.2))
    (hs : PolyTimeOn w (fun u => s (f u)))
    (hj : PolyTimeOn w (fun u => List.replicate (j u).val true)) :
    PolyTimeOn w (fun u => a (f u) (j u)) :=
  (hs.pair hj).trans (ha.reindex (fun u => ⟨f u, j u⟩))

private def best {n : ℕ} (a : Fin n → ℤ) (start : Fin n) : ℕ → Fin n
  | 0 => start
  | j + 1 =>
    let b := best a start j
    if h : j < n then
      if a b < a ⟨j, h⟩ then ⟨j, h⟩ else b
    else b

private lemma best_step {n : ℕ} (a : Fin n → ℤ) (start j : Fin n) :
    best a start (j.val + 1) =
      if a (best a start j.val) < a j then j else best a start j.val := by
  rw [best, dif_pos j.isLt]

private lemma best_spec {n : ℕ} (a : Fin n → ℤ) (start : Fin n) (m : ℕ)
    (hm : m ≤ n) (j : Fin n) (hj : j.val < m) : a j ≤ a (best a start m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [best, dif_pos (show m < n from hm)]
    by_cases he : j.val = m
    · subst m
      split <;> simp_all
    · have := ih (by omega) (by omega)
      split <;> omega

/-- Find an index maximizing a family of signed scores.
[AB09, §2.2]
**Proof sketch.** Retain the best index so far, initially zero. Compare
its score with the current one and replace it only on strict improvement.
The unary size of the index is bounded by the length of the range. -/
theorem argMaxZ {N : I → ℕ} {a : (i : I) → Fin (N i) → ℤ}
    (hn : PolyTimeOn s (fun i => List.replicate (N i) true)) (hp : ∀ i, 0 < N i)
    (ha : PolyTimeOn (fun u : (i : I) × Fin (N i) =>
      pairEncode (s u.1) (List.replicate u.2.val true))
      (fun u => signedWord (a u.1 u.2))) :
    ∃ j : (i : I) → Fin (N i), PolyTimeOn s (fun i => List.replicate (j i).val true) ∧
      ∀ i l, a i l ≤ a i (j i) := by
  let b := fun i => best (a i) ⟨0, hp i⟩
  let X := fun i j => List.replicate (b i j).val true
  refine ⟨fun i => b i (N i), ?_, fun i l => best_spec _ _ _ le_rfl l l.isLt⟩
  refine iterateCtx X hn hn (const s []) ?_ ?_
  · let w := fun u : (i : I) × Fin (N i) => pairEncode (s u.1)
      (pairEncode (List.replicate u.2.val true) (X u.1 u.2.val))
    have hw := refl w
    dsimp only [w] at hw
    have h1 := (hw.fst.pair hw.snd.snd).trans
      (ha.reindex (fun u : (i : I) × Fin (N i) => ⟨u.1, b u.1 u.2.val⟩))
    have h2 := (hw.fst.pair hw.snd.fst).trans ha
    refine ((h1.ltZ h2).branch hw.snd.fst hw.snd.snd).congr ?_
    intro u
    dsimp only [X, b]
    rw [best_step]
    simp only [decide_eq_true_eq]
    split <;> rfl
  · intro i j _
    simp only [X, List.length_replicate]
    exact (b i j).isLt.le

end PolyTimeOn
end Complexity
