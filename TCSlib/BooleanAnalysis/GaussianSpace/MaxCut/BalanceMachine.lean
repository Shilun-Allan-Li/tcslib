/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.IntegerBalance
import TCSlib.Complexity.ClassP.BinaryArith.Matrix

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# A binary polynomial-time machine for diagonal balancing

## Main definitions

Matrices use signed binary entries and dimensions and counters use unary
words. The state kept between rounds is just the shifted integer matrix.

## Main results

Compute powers, choose a largest and smallest diagonal, and perform the
prescribed update if the integer comparison succeeds. Iterate this operation
for a unary number of rounds using a bound on the size of the shifted matrix.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §11.7, numerical tolerance preceding (11.34).
* [AB09] S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, §2.2.
-/

namespace BooleanAnalysis.GaussianSpace.MaxCut.IntegerBalance

open Complexity Turing Matrix
open Complexity.PolyTimeOn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
private abbrev unaryWord (n : ℕ) := List.replicate n true

variable {I : Type} {s : I → List Bool} {n q m : I → ℕ} {A : (i : I) → Square (n i)}

/-- Locate both extremes of the diagonal by maximizing its entries and
their negatives. -/
private lemma extremes (hn : PolyTimeOn s (fun i => unaryWord (n i)))
    (hp : ∀ i, 0 < n i) (ha : PolyTimeOn s (fun i => matrixWord (A i))) :
    ∃ u v : (i : I) → Fin (n i),
      PolyTimeOn s (fun i => unaryWord (u i).val) ∧
      PolyTimeOn s (fun i => unaryWord (v i).val) ∧
      ∀ i j, A i (u i) (u i) ≤ A i j j ∧ A i j j ≤ A i (v i) (v i) := by
  have hw := PolyTimeOn.refl (fun r : (i : I) × Fin (n i) =>
    pairEncode (s r.1) (unaryWord r.2.val))
  have h := (hw.fst.trans (ha.reindex Sigma.fst)).entry hw.snd hw.snd
  obtain ⟨u, hu, hmin⟩ := hn.argMaxZ (a := fun i j => -A i j j) hp h.negZ
  obtain ⟨v, hv, hmax⟩ := hn.argMaxZ (a := fun i j => A i j j) hp h
  exact ⟨u, v, hu, hv, fun i j => ⟨neg_le_neg_iff.mp (hmin i j), hmax i j⟩⟩

/-- A single diagonal entry is a matrix of two index equality tests. -/
private lemma single_word {j : (i : I) → Fin (n i)}
    (hn : PolyTimeOn s (fun i => unaryWord (n i)))
    (hj : PolyTimeOn s (fun i => unaryWord (j i).val))
    (hm : PolyTimeOn s (fun i => unaryWord (m i))) :
    PolyTimeOn s (fun i => matrixWord (single (j i) (j i) (m i : ℤ))) := by
  apply hn.matrix
  let R := (i : I) × Fin (n i) × Fin (n i)
  have hw := PolyTimeOn.refl (fun r : R =>
    pairEncode (pairEncode (s r.1) (unaryWord r.2.1.val)) (unaryWord r.2.2.val))
  have idx := hw.fst.fst.trans (hj.reindex (fun r : R => r.1))
  have val := hw.fst.fst.trans (hm.toBits.natZ.reindex (fun r : R => r.1))
  refine ((idx.lenEq hw.fst.snd).branch ((idx.lenEq hw.snd).branch val (PolyTimeOn.const _ (signedWord 0)))
    (PolyTimeOn.const _ (signedWord 0))).congr ?_
  rintro ⟨i, a, b⟩
  simp only [unaryWord, List.length_replicate, decide_eq_true_eq, ← Fin.ext_iff]
  split_ifs with h1 h2
  · subst a b
    rw [single_apply_same]
  · rw [single_apply_of_ne _ _ _ _ _ (by grind)]
  · rw [single_apply_of_ne _ _ _ _ _ (by grind)]


/-- Add and subtract two computable integer matrices entrywise. -/
private lemma update_word {B C : (i : I) → Square (n i)}
    (hn : PolyTimeOn s (fun i => unaryWord (n i)))
    (ha : PolyTimeOn s (fun i => matrixWord (A i)))
    (hb : PolyTimeOn s (fun i => matrixWord (B i)))
    (hc : PolyTimeOn s (fun i => matrixWord (C i))) :
    PolyTimeOn s (fun i => matrixWord (A i + B i - C i)) := by
  apply hn.matrix
  let R := (i : I) × Fin (n i) × Fin (n i)
  have hw := PolyTimeOn.refl (fun r : R =>
    pairEncode (pairEncode (s r.1) (unaryWord r.2.1.val)) (unaryWord r.2.2.val))
  have read {M : (i : I) → Square (n i)} (hm : PolyTimeOn s (fun i => matrixWord (M i))) :=
    (hw.fst.fst.trans (hm.reindex (fun r : R => r.1))).entry hw.fst.snd hw.snd
  exact ((read ha).addZ (read hb)).subZ (read hc)

/-- Compute one admissible step, testing just the gap between the two
extremes of the power diagonal.
**Proof sketch.** Look up the two extremal entries and compare their scaled
difference to twice the trace. Branch between the two-entry update and
the unchanged matrix. -/
private lemma compute_step (hn : PolyTimeOn s (fun i => unaryWord (n i)))
    (hp : ∀ i, 0 < n i) (hq : PolyTimeOn s (fun i => unaryWord (q i)))
    (hm : PolyTimeOn s (fun i => unaryWord (m i)))
    (ha : PolyTimeOn s (fun i => matrixWord (A i))) :
    ∃ B : (i : I) → Square (n i), PolyTimeOn s (fun i => matrixWord (B i)) ∧
      ∀ i, Step (m i) (q i) (A i) (B i) := by
  let P := fun i => A i ^ (q i + q i)
  have hP := hn.matrixPow ha (hq.addU hq)
  obtain ⟨u, v, hu, hv, hex⟩ := extremes hn hp hP
  have hgap := hq.toBits.natZ.mulZ ((hP.entry hv hv).subZ (hP.entry hu hu))
  have htr := (PolyTimeOn.const s (signedWord 2)).mulZ (hn.traceZ hP)
  have hupdate := update_word hn ha (single_word hn hu hm) (single_word hn hv hm)
  let B := fun i => if 2 * (P i).trace <
      (q i : ℤ) * (P i (v i) (v i) - P i (u i) (u i)) then
    A i + single (u i) (u i) (m i : ℤ) - single (v i) (v i) (m i : ℤ) else A i
  refine ⟨B, ((htr.ltZ hgap).branch hupdate ha).congr ?_, ?_⟩
  · intro i
    simp only [decide_eq_true_eq, B, P, apply_ite matrixWord]
  · intro i
    rw [step_iff]
    unfold B
    split
    · next h => exact Or.inr ⟨u i, v i, h, rfl⟩
    · next h =>
      refine Or.inl ⟨rfl, fun x y => le_trans ?_ (le_of_not_gt h)⟩
      exact mul_le_mul_of_nonneg_left (sub_le_sub (hex i y).2 (hex i x).1) (by positivity)


/-- A single transfer increases any entry's magnitude by at most m.
**Proof sketch.** Each added or subtracted diagonal matrix contributes
either zero or m. -/
private lemma step_size {d m q : ℕ} {X Y : Square d} (hs : Step m q X Y)
    (i j : Fin d) : (Y i j).natAbs ≤ (X i j).natAbs + m := by
  rcases (step_iff ..).mp hs with ⟨rfl, _⟩ | ⟨u, v, _, rfl⟩
  · omega
  · have hu (l : Fin d) :
        (single l l (m : ℤ) : Square d) i j = m ∨ (single l l (m : ℤ) : Square d) i j = 0 := by
      by_cases h : l = i ∧ l = j
      · obtain ⟨rfl, rfl⟩ := h
        exact Or.inl (single_apply_same _ _ _)
      · exact Or.inr (single_apply_of_ne _ _ _ _ _ h)
    rw [Matrix.sub_apply, Matrix.add_apply]
    have := hu u
    have := hu v
    omega

/-- A uniform unary bound on the bit length of all shifted-matrix words. -/
private lemma word_bound {T b : I → ℕ} (hn : PolyTimeOn s (fun i => unaryWord (n i)))
    (hm : PolyTimeOn s (fun i => unaryWord (m i)))
    (ht : PolyTimeOn s (fun i => unaryWord (T i)))
    (hb : PolyTimeOn s (fun i => unaryWord (b i)))
    (X : (i : I) → ℕ → Square (n i)) (hinit : ∀ i u v, (X i 0 u v).natAbs ≤ b i)
    (hs : ∀ i j, Step (m i) (q i) (X i j) (X i (j + 1))) :
    ∃ cap, PolyTimeOn s cap ∧ ∀ i j, j ≤ T i → (matrixWord (X i j)).length ≤ (cap i).length := by
  have hsize (i : I) (j : ℕ) (u v : Fin (n i)) :
      (X i j u v).natAbs ≤ b i + j * m i := by
    induction j with
    | zero => simpa using hinit i u v
    | succ j ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact (step_size (hs i j) u v).trans (Nat.add_le_add_right ih _)
  have two := PolyTimeOn.const s (List.replicate 2 true)
  have k := hb.addU (ht.mulU hm)
  have slot := (k.scale 3).addU two
  have row := hn.mulU ((slot.scale 2).addU two)
  refine ⟨_, hn.mulU ((row.scale 2).addU two), ?_⟩
  intro i j hj
  simp only [List.length_replicate]
  refine length_matrixWord _ fun u v => lt_of_le_of_lt ?_ Nat.lt_two_pow_self
  exact (hsize i j u v).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)

/-- Polynomially many integer balancing steps can be performed on an
encoded family of bounded matrices. [AB09, §2.2]

**Proof sketch.** Apply the one-step construction simultaneously to every
possible current matrix paired with the original input. Iterate the resulting
fixed transition with the family size guard. Matrix powers are recomputed
within each step, so only the shifted entries contribute to the state size. -/
theorem run_steps {T b : I → ℕ} (hn : PolyTimeOn s (fun i => unaryWord (n i)))
    (hp : ∀ i, 0 < n i) (hq : PolyTimeOn s (fun i => unaryWord (q i)))
    (hm : PolyTimeOn s (fun i => unaryWord (m i)))
    (ht : PolyTimeOn s (fun i => unaryWord (T i)))
    (hb : PolyTimeOn s (fun i => unaryWord (b i)))
    (ha : PolyTimeOn s (fun i => matrixWord (A i)))
    (hinit : ∀ i u v, (A i u v).natAbs ≤ b i) :
    ∃ X : (i : I) → ℕ → Square (n i),
      (∀ i, X i 0 = A i) ∧ (∀ i j, Step (m i) (q i) (X i j) (X i (j + 1))) ∧
      PolyTimeOn s (fun i => matrixWord (X i (T i))) := by
  let J := (i : I) × Square (n i)
  have hw := PolyTimeOn.refl (fun r : J => pairEncode (s r.1) (matrixWord r.2))
  obtain ⟨B, hB, hstep⟩ := compute_step (hw.fst.trans (hn.reindex Sigma.fst))
    (fun r => hp r.1) (hw.fst.trans (hq.reindex Sigma.fst))
    (hw.fst.trans (hm.reindex Sigma.fst)) hw.snd
  let advance := fun (i : I) (M : Square (n i)) => B ⟨i, M⟩
  let X := fun i j => (advance i)^[j] (A i)
  have hs (i : I) (j : ℕ) : Step (m i) (q i) (X i j) (X i (j + 1)) := by
    dsimp only [X]
    rw [Function.iterate_succ_apply']
    exact hstep ⟨i, X i j⟩
  obtain ⟨cap, hc, hlen⟩ := word_bound hn hm ht hb X hinit hs
  refine ⟨X, fun _ => rfl, hs, iterateCtx (fun i j => matrixWord (X i j)) ht hc ha ?_ hlen⟩
  have h := PolyTimeOn.refl (fun u : (i : I) × Fin (T i) => pairEncode (s u.1)
    (pairEncode (unaryWord u.2.val) (matrixWord (X u.1 u.2.val))))
  refine ((h.fst.pair h.snd.snd).trans
    (hB.reindex (fun u : (i : I) × Fin (T i) => ⟨u.1, X u.1 u.2.val⟩))).congr ?_
  intro u
  dsimp only [X]
  rw [Function.iterate_succ_apply']


/-- Select the largest absolute entry of a signed matrix by two
successive maximizations.
**Proof sketch.** Find the largest magnitude in each row as an indexed
computation. Then maximize this score over the row index. -/
theorem max_entry (hn : PolyTimeOn s (fun i => unaryWord (n i)))
    (hp : ∀ i, 0 < n i) (ha : PolyTimeOn s (fun i => matrixWord (A i))) :
    ∃ M : I → ℕ, PolyTimeOn s (fun i => (M i).bits) ∧
      (∀ i j l, (A i j l).natAbs ≤ M i) ∧ ∀ i, ∃ j l, (A i j l).natAbs = M i := by
  let J := (i : I) × Fin (n i)
  let w := fun u : J => pairEncode (s u.1) (unaryWord u.2.val)
  have hw := PolyTimeOn.refl w
  dsimp only [w] at hw
  let score := fun (u : J) j => (A u.1 u.2 j).natAbs
  have h := PolyTimeOn.refl (fun r : (u : J) × Fin (n u.1) =>
    pairEncode (w r.1) (unaryWord r.2.val))
  dsimp only [w] at h
  have read := (h.fst.fst.trans (ha.reindex
    (fun r : (u : J) × Fin (n u.1) => r.1.1))).entry h.fst.snd h.snd
  obtain ⟨col, hc, hcol⟩ := (hw.fst.trans (hn.reindex Sigma.fst)).argMaxZ
    (a := fun u j => (score u j : ℤ)) (fun u => hp u.1) read.absZ.natZ
  have hval := ((hw.fst.trans (ha.reindex Sigma.fst)).entry hw.snd hc).absZ
  obtain ⟨row, hr, hrow⟩ := hn.argMaxZ (a := fun i j =>
    (score ⟨i, j⟩ (col ⟨i, j⟩) : ℤ)) hp hval.natZ
  refine ⟨fun i => score ⟨i, row i⟩ (col ⟨i, row i⟩),
    ((PolyTimeOn.refl s).pair hr).trans (hval.reindex (fun i => ⟨i, row i⟩)), ?_,
    fun i => ⟨_, _, rfl⟩⟩
  intro i j l
  exact Int.ofNat_le.mp ((hcol ⟨i, j⟩ l).trans (hrow i j))

/-- The unary bounds for the scale, reciprocal step size and number of
rounds are polynomial-time computable from the dimension.
**Proof sketch.** Build each polynomial by addition and multiplication
of unary values. -/
theorem sizes (hn : PolyTimeOn s (fun i => unaryWord (n i))) (t : ℕ) :
    PolyTimeOn s (fun i => unaryWord (scale (n i) t)) ∧
    PolyTimeOn s (fun i => unaryWord (shift (n i))) ∧
    PolyTimeOn s (fun i => unaryWord (denominator (scale (n i) t))) ∧
    PolyTimeOn s (fun i => unaryWord (rounds (n i) (scale (n i) t))) := by
  have c (k : ℕ) := PolyTimeOn.const s (List.replicate k true)
  have hn' := hn.addU (c 1)
  have hK : PolyTimeOn s (fun i => unaryWord (shift (n i))) :=
    ((c 4).mulU hn').congr fun i => by rw [shift_eq]
  have hq : PolyTimeOn s (fun i => unaryWord (scale (n i) t)) :=
    (((c 128).mulU ((hn'.mulU hn').mulU hn')).mulU (c t)).congr
      fun i => by rw [scale_eq, pow_succ, pow_two]
  have hd : PolyTimeOn s (fun i => unaryWord (denominator (scale (n i) t))) :=
    (((c 16).mulU hq).mulU hq).congr fun i => by rw [denominator_eq]
  exact ⟨hq, hK, hd, (((hd.mulU hq).mulU (hK.addU (c 2))).mulU
    (hn.addU (hK.mulU ((hq.addU hq).addU (c 1))))).congr fun i => by rw [rounds_eq]⟩

end BooleanAnalysis.GaussianSpace.MaxCut.IntegerBalance
