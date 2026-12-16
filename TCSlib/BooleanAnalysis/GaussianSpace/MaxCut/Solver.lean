/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.BalanceMachine
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.IntegerRounding

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Computing the approximate SDP rows

## Main definitions

The internal grid converts a signed binary entry x to the signed quotient
of qx by the maximum entry magnitude, rounding toward zero.

## Main results

A polynomial-time computation of the initial integer matrix suffices to
produce an encoded integer assignment of additive accuracy 1/t.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §11.7, (SDP) and the numerical tolerance preceding (11.34).
* [AB09] S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, §2.2.
-/

namespace BooleanAnalysis.GaussianSpace.MaxCut.IntegerBalance

open Complexity Turing Matrix Hypercontractivity
open Complexity.PolyTimeOn

private abbrev Mtx (d : ℕ) := Matrix (Fin d) (Fin d) ℤ
private abbrev unary (a : ℕ) := List.replicate a true

private def grid (q M : ℕ) (x : ℤ) : ℤ :=
  ((q * x.toNat / M : ℕ) : ℤ) - ((q * (-x).toNat / M : ℕ) : ℤ)

/-- The unsigned division outputs at most q and has remainder at most M. -/
private lemma quotient_bound {a M : ℕ} (h : a ≤ M) (q : ℕ) :
    q * a / M ≤ q ∧ |(q : ℤ) * a - (M : ℤ) * (q * a / M : ℕ)| ≤ M := by
  rcases Nat.eq_zero_or_pos M with rfl | hm
  · simp [show a = 0 by omega]
  have hd := Nat.div_le_div_right (Nat.mul_le_mul_left q h) (c := M)
  rw [Nat.mul_div_cancel _ hm] at hd
  refine ⟨hd, ?_⟩
  have he := Nat.mod_add_div (q * a) M
  have hr := Nat.mod_lt (q * a) hm
  rw [abs_le]
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  constructor <;> omega

/-- Truncation on the signed grid gives a bounded integer with at most
one unit of rounding error.
**Proof sketch.** At most one of the two natural quotients is nonzero.
Apply the division bound with the magnitude of the entry. -/
private lemma grid_bound {x : ℤ} {M : ℕ} (hx : x.natAbs ≤ M) (q : ℕ) :
    (grid q M x).natAbs ≤ q ∧ |(q : ℤ) * x - (M : ℤ) * grid q M x| ≤ M := by
  obtain ⟨hb, he⟩ := quotient_bound hx q
  by_cases h : 0 ≤ x
  · have heq : grid q M x = (q * x.natAbs / M : ℕ) := by
      simp [grid, show x.toNat = x.natAbs by omega, show (-x).toNat = 0 by omega]
    rw [heq]
    rw [Int.natCast_natAbs, abs_of_nonneg h] at he
    exact ⟨by rw [Int.natAbs_natCast]; exact hb, he⟩
  · have heq : grid q M x = -((q * x.natAbs / M : ℕ) : ℤ) := by
      simp [grid, show (-x).toNat = x.natAbs by omega, show x.toNat = 0 by omega]
    rw [heq]
    rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge h), mul_neg, ← neg_add', abs_neg] at he
    rw [Int.natAbs_neg, Int.natAbs_natCast, mul_neg, sub_neg_eq_add]
    exact ⟨hb, he⟩

variable {I : Type} {s : I → List Bool} {n q m M : I → ℕ} {A : (i : I) → Mtx (n i)}

private lemma grid_poly {x : I → ℤ} (hq : PolyTimeOn s (fun i => unary (q i)))
    (hM : PolyTimeOn s (fun i => (M i).bits))
    (hx : PolyTimeOn s (fun i => signedWord (x i))) :
    PolyTimeOn s (fun i => signedWord (grid (q i) (M i) (x i))) :=
  ((hq.toBits.mulB hx.posZ).divB hM).diffZ ((hq.toBits.mulB hx.negPartZ).divB hM)


/-- Tabulate the rounded signed coefficients in the unary layout expected
by the rounding machine.
**Proof sketch.** Binary division computes each grid point. Its magnitude
is bounded by q, permitting unary conversion with a computed cap. -/
private lemma grid_output (hn : PolyTimeOn s (fun i => unary (n i)))
    (hq : PolyTimeOn s (fun i => unary (q i)))
    (hM : PolyTimeOn s (fun i => (M i).bits))
    (ha : PolyTimeOn s (fun i => matrixWord (A i)))
    (hmax : ∀ i j l, (A i j l).natAbs ≤ M i) (k : ℕ) :
    PolyTimeOn s (fun i => IntegerRounding.encode k
      (fun j l => grid (q i) (M i) (A i j l))) := by
  simp only [IntegerRounding.encode_eq]
  apply hn.tabulate
  let J := (i : I) × Fin (n i)
  let w := fun u : J => pairEncode (s u.1) (unary u.2.val)
  have hw := PolyTimeOn.refl w
  dsimp only [w] at hw
  apply (hw.fst.trans (hn.reindex Sigma.fst)).tabulate
  let R := (u : J) × Fin (n u.1)
  have h := PolyTimeOn.refl (fun r : R => pairEncode (w r.1) (unary r.2.val))
  dsimp only [w] at h
  have hq' := h.fst.fst.trans (hq.reindex fun r : R => r.1.1)
  have hM' := h.fst.fst.trans (hM.reindex fun r : R => r.1.1)
  have ha' := h.fst.fst.trans (ha.reindex fun r : R => r.1.1)
  have hv := grid_poly hq' hM' (ha'.entry h.fst.snd h.snd)
  have hb (r : R) := (grid_bound (hmax r.1.1 r.1.2 r.2) (q r.1.1)).1
  refine ((PolyTimeOn.const _ (List.replicate k true)).mulU h.snd).pair
    ((hv.posZ.toUnary hq' ?_).pair (hv.negPartZ.toUnary hq' ?_))
  all_goals intro r; have := hb r; omega

/-- Computing the initial shifted integer matrix suffices for computing
the approximate SDP assignment with tolerance 1/t. [OD14, §11.7, (SDP)]

**Proof sketch.** Compile all unary parameters, run the balancing loop,
and power the resulting matrix. Maximize the absolute entries to obtain
the grid denominator. The exact integer trajectory and the division
remainder bound give the approximation, and tabulation gives the output
in the prescribed unary format. -/
theorem solve {G : (i : I) → WeightedDigraph (Fin (n i))} (hG : ∀ i, IsValid (G i))
    {t : ℕ} (ht : 0 < t) (k : ℕ) (hn : PolyTimeOn s (fun i => unary (n i)))
    (hp : ∀ i, 0 < n i) (hm : PolyTimeOn s (fun i => unary (m i))) (hm₀ : ∀ i, 0 < m i)
    (ha : PolyTimeOn s (fun i => matrixWord (A i)))
    (hoff : ∀ i u v, u ≠ v → (A i u v : ℝ) =
      -(m i : ℝ) * denominator (scale (n i) t) * (G i).edgeWeight u v)
    (hdiag : ∀ i u, A i u u = (m i : ℤ) * denominator (scale (n i) t) * shift (n i)) :
    ∃ S : List Bool → List Bool, PolyTimeComputable S ∧
      ∀ i, ∃ (V : Fin (n i) → Fin (n i) → ℤ)
        (U : Fin (n i) → EuclideanSpace ℝ (Fin (n i))),
        S (s i) = IntegerRounding.encode k V ∧ IsSDPAssignment U ∧
        (∀ u, ∃ c : ℝ, 0 < c ∧ ∀ j, U u j = c * V u j) ∧
        sdpOptimum (G i) - 1 / t ≤ sdpValue (G i) U := by
  obtain ⟨hq, hK, hd, hT⟩ := sizes hn t
  have hi (i : I) (u v : Fin (n i)) :
      (A i u v).natAbs ≤ m i * denominator (scale (n i) t) * shift (n i) := by
    by_cases huv : u = v
    · subst v
      rw [hdiag]
      simp [Int.natAbs_mul]
    · have hweight : (G i).edgeWeight u v ≤ 1 := by
        rw [← (hG i).2.2.1]
        exact (Finset.single_le_sum (f := (G i).edgeWeight u)
          (fun j _ => (hG i).1 u j) (Finset.mem_univ v)).trans
          (Finset.single_le_sum (f := fun a => ∑ b, (G i).edgeWeight a b)
            (fun a _ => Finset.sum_nonneg fun b _ => (hG i).1 a b) (Finset.mem_univ u))
      have h1 : (G i).edgeWeight u v ≤ (shift (n i) : ℝ) :=
        hweight.trans (by rw [shift_eq]; push_cast; linarith)
      apply Nat.cast_le (α := ℝ) |>.mp
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, hoff i u v huv,
        neg_mul, neg_mul, abs_neg, abs_of_nonneg
          (mul_nonneg (by positivity) ((hG i).1 u v))]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨X, h0, hs, hx⟩ := run_steps hn hp hq hm hT ((hm.mulU hd).mulU hK) ha hi
  have hP := hn.matrixPow hx hq
  obtain ⟨M, hM, hmax, hatt⟩ := max_entry hn hp hP
  obtain ⟨S, hS, hout⟩ := grid_output hn hq hM hP hmax k
  refine ⟨S, hS, fun i => ?_⟩
  letI : NeZero (n i) := ⟨(hp i).ne'⟩
  let q := scale (n i) t
  let P := X i (rounds (n i) q) ^ q
  let V := fun j l => grid q (M i) (P j l)
  have hmax' (j l) : |P j l| ≤ (M i : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (hmax i j l)
  obtain ⟨u, v, he⟩ := hatt i
  have he' : |P u v| = (M i : ℤ) := by rw [← Int.natCast_natAbs, ← he]
  obtain ⟨U, hU, hnorm, hopt⟩ := integer_solver_correct (hG i) ht rfl (hm₀ i)
    (X i) (by rw [h0]; exact hoff i) (by rw [h0]; exact hdiag i) (hs i)
    V hmax' ⟨u, v, he'⟩ (fun j l => (grid_bound (hmax i j l) q).2)
  exact ⟨V, U, hout i, hU, hnorm, hopt⟩

end BooleanAnalysis.GaussianSpace.MaxCut.IntegerBalance
