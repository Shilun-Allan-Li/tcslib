/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.Complexity.ClassP.BinaryArith.Signed
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Polynomial-time integer matrix operations

## Main definitions

A square matrix is encoded as a list of rows of signed binary words.

## Main results

Entry lookup, tabulation, products, traces and powers with a unary exponent
are polynomial-time operations on encoded families.

## References

* [AB09] S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, §2.2, polynomial-time computations.
-/

namespace Complexity

open Turing BinArith Matrix

/-- A matrix word is an encoded list of rows of signed binary entries. -/
def matrixWord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : List Bool :=
  encWords (List.ofFn fun i => encWords (List.ofFn fun j => signedWord (A i j)))

/-- Matrix entries appear in row-major order with two levels of word framing. -/
lemma matrixWord_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    matrixWord A = encWords (List.ofFn fun i =>
      encWords (List.ofFn fun j => signedWord (A i j))) := rfl

/-- The encoding length is bounded by a quadratic number of signed slots
when every entry has magnitude less than 2^k.
**Proof sketch.** Apply the word list length bound twice. -/
lemma length_matrixWord {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, (A i j).natAbs < 2 ^ k) :
    (matrixWord A).length ≤ n * (2 * (n * (2 * (3 * k + 2) + 2)) + 2) := by
  rw [matrixWord_eq]
  refine (length_encWords_le _ (n * (2 * (3 * k + 2) + 2)) ?_).trans (by simp)
  intro w hw
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
  refine (length_encWords_le _ (3 * k + 2) ?_).trans (by simp)
  intro w hw
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
  exact length_signedWord (h i j)

namespace PolyTimeOn

variable {I : Type} {s : I → List Bool} {n : I → ℕ}
  {A B : (i : I) → Matrix (Fin (n i)) (Fin (n i)) ℤ}

/-- Look up an integer matrix entry using two unary indices. -/
theorem entry {u v : (i : I) → Fin (n i)}
    (a : PolyTimeOn s (fun i => matrixWord (A i)))
    (hu : PolyTimeOn s (fun i => List.replicate (u i).val true))
    (hv : PolyTimeOn s (fun i => List.replicate (v i).val true)) :
    PolyTimeOn s (fun i => signedWord (A i (u i) (v i))) := by
  simp only [matrixWord_eq] at a
  exact (a.get hu).get hv

/-- Tabulate a matrix by two nested maps over the unary index range. -/
theorem matrix (hn : PolyTimeOn s (fun i => List.replicate (n i) true))
    (ha : PolyTimeOn (fun r : (i : I) × Fin (n i) × Fin (n i) =>
      pairEncode (pairEncode (s r.1) (List.replicate r.2.1.val true))
        (List.replicate r.2.2.val true))
      (fun r => signedWord (A r.1 r.2.1 r.2.2))) :
    PolyTimeOn s (fun i => matrixWord (A i)) := by
  simp only [matrixWord_eq]
  apply hn.tabulate
  let w := fun u : (i : I) × Fin (n i) => pairEncode (s u.1) (List.replicate u.2.val true)
  have hw := refl w
  dsimp only [w] at hw
  apply (hw.fst.trans (hn.reindex Sigma.fst)).tabulate
  exact ha.reindex (fun r : (u : (i : I) × Fin (n i)) × Fin (n u.1) => ⟨r.1.1, r.1.2, r.2⟩)

/-- The trace is the sum of diagonal lookups. -/
theorem traceZ (hn : PolyTimeOn s (fun i => List.replicate (n i) true))
    (a : PolyTimeOn s (fun i => matrixWord (A i))) :
    PolyTimeOn s (fun i => signedWord (A i).trace) := by
  refine hn.sumZ (a := fun i j => A i j j) ?_
  have hw := refl (fun u : (i : I) × Fin (n i) =>
    pairEncode (s u.1) (List.replicate u.2.val true))
  exact (hw.fst.trans (a.reindex Sigma.fst)).entry hw.snd hw.snd

/-- Compute a matrix product by tabulating its signed dot products.
**Proof sketch.** The inner sum gets its two factors by looking up a
row and column in the original inputs. -/
theorem matrixMul (hn : PolyTimeOn s (fun i => List.replicate (n i) true))
    (a : PolyTimeOn s (fun i => matrixWord (A i)))
    (b : PolyTimeOn s (fun i => matrixWord (B i))) :
    PolyTimeOn s (fun i => matrixWord (A i * B i)) := by
  apply hn.matrix
  let R := (i : I) × Fin (n i) × Fin (n i)
  let w := fun r : R => pairEncode (pairEncode (s r.1) (List.replicate r.2.1.val true))
    (List.replicate r.2.2.val true)
  have hw := refl w
  dsimp only [w] at hw
  simp only [Matrix.mul_apply]
  apply (hw.fst.fst.trans (hn.reindex (fun r : R => r.1))).sumZ
  have hz := refl (fun u : (r : R) × Fin (n r.1) =>
    pairEncode (w u.1) (List.replicate u.2.val true))
  dsimp only [w] at hz
  have hs := hz.fst.fst.fst
  exact ((hs.trans (a.reindex (fun u : (r : R) × Fin (n r.1) => u.1.1))).entry hz.fst.fst.snd hz.snd).mulZ
    ((hs.trans (b.reindex (fun u : (r : R) × Fin (n r.1) => u.1.1))).entry hz.snd hz.fst.snd)


/-- Tabulating a Kronecker delta gives the identity matrix. -/
theorem matrixOne (hn : PolyTimeOn s (fun i => List.replicate (n i) true)) :
    PolyTimeOn s (fun i => matrixWord (1 : Matrix (Fin (n i)) (Fin (n i)) ℤ)) := by
  apply hn.matrix
  have hw := refl (fun r : (i : I) × Fin (n i) × Fin (n i) =>
    pairEncode (pairEncode (s r.1) (List.replicate r.2.1.val true))
      (List.replicate r.2.2.val true))
  refine ((hw.fst.snd.lenEq hw.snd).branch (const _ (signedWord 1))
    (const _ (signedWord 0))).congr ?_
  rintro ⟨i, u, v⟩
  simp [Matrix.one_apply, Fin.ext_iff, apply_ite signedWord]

/-- Each entry has bit length at most the encoded matrix length. -/
private lemma entry_bound {d : ℕ} (P : Matrix (Fin d) (Fin d) ℤ) (i j : Fin d) :
    (P i j).natAbs < 2 ^ (matrixWord P).length := by
  let row := encWords (List.ofFn fun l => signedWord (P i l))
  have hrow : row ∈ decWords (matrixWord P) := by
    rw [matrixWord_eq, decWords_encWords]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  have hj : signedWord (P i j) ∈ decWords row := by
    dsimp only [row]
    rw [decWords_encWords]
    exact List.mem_ofFn.mpr ⟨j, rfl⟩
  have hlen := (length_le_of_mem_decWords hj).trans (length_le_of_mem_decWords hrow)
  rw [signedWord_eq, length_pairEncode] at hlen
  have lt (a : ℕ) (ha : a.bits.length ≤ (matrixWord P).length) :
      a < 2 ^ (matrixWord P).length := by
    have h := LogProg.bitsVal_lt_two_pow a.bits
    rw [LogProg.bitsVal_bits] at h
    exact h.trans_le (Nat.pow_le_pow_right (by decide) ha)
  have := lt (P i j).toNat (by omega)
  have := lt (-(P i j)).toNat (by omega)
  omega

/-- Raising a d by d matrix to power p increases the bit budget by at
most p times the input length plus pd.
**Proof sketch.** Bound the absolute value of each partial dot product
by d times the two entry bounds and use d < 2^d. -/
private lemma power_bound {d : ℕ} (P : Matrix (Fin d) (Fin d) ℤ) (p : ℕ) (i j : Fin d) :
    ((P ^ p) i j).natAbs < 2 ^ (1 + p * (d + (matrixWord P).length)) := by
  let L := (matrixWord P).length
  induction p generalizing i j with
  | zero => simp [Matrix.one_apply]; split <;> decide
  | succ p ih =>
    let B := 1 + p * (d + L)
    have he (l : Fin d) (_ : l ∈ Finset.univ) :
        |(P ^ p) i l * P l j| ≤ (2 : ℤ) ^ B * 2 ^ L := by
      rw [← Int.natCast_natAbs, Int.natAbs_mul, Nat.cast_mul]
      exact mul_le_mul (by exact_mod_cast (ih i l).le)
        (by exact_mod_cast (entry_bound P l j).le) (by positivity) (by positivity)
    have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum he)
    rw [← Int.natCast_natAbs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    rw [pow_succ, Matrix.mul_apply]
    refine lt_of_le_of_lt (show _ ≤ d * (2 ^ B * 2 ^ L) by exact_mod_cast hs) ?_
    refine (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)).trans_eq ?_
    rw [← pow_add, ← pow_add]
    congr 1
    dsimp only [B, L]
    ring


/-- Integer matrix powers are polynomial time for unary exponents.
[AB09, §2.2]
**Proof sketch.** Start from the identity and multiply by the fixed
input matrix once per counter symbol. Compute a word long enough for all
intermediate matrix encodings from the exponent and input lengths. -/
theorem matrixPow {p : I → ℕ} (hn : PolyTimeOn s (fun i => List.replicate (n i) true))
    (a : PolyTimeOn s (fun i => matrixWord (A i)))
    (hp : PolyTimeOn s (fun i => List.replicate (p i) true)) :
    PolyTimeOn s (fun i => matrixWord (A i ^ p i)) := by
  let X := fun i j => matrixWord (A i ^ j)
  have two := const s (List.replicate 2 true)
  have k := (const s (List.replicate 1 true)).addU (hp.mulU (hn.addU a.unary))
  have slot := ((k.scale 3).addU two).unary
  have row := hn.mulU ((slot.scale 2).addU two)
  have bound := hn.mulU ((row.scale 2).addU two)
  refine iterateCtx X hp bound (hn.matrixOne.congr fun i => by simp [X]) ?_ ?_
  · have hw := refl (fun u : (i : I) × Fin (p i) =>
      pairEncode (s u.1) (pairEncode (List.replicate u.2.val true) (X u.1 u.2.val)))
    dsimp only [X] at hw
    have hd := hw.fst.trans (hn.reindex Sigma.fst)
    exact (hd.matrixMul hw.snd.snd (hw.fst.trans (a.reindex Sigma.fst))).congr fun u =>
      by dsimp only [X]; rw [pow_succ]
  · intro i j hj
    simp only [List.length_replicate]
    refine length_matrixWord _ fun l r => (power_bound (A i) j l r).trans_le ?_
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)

end PolyTimeOn
end Complexity
