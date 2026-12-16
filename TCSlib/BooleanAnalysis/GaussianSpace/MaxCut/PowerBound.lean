/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# A trace-power estimate for the Max-Cut SDP solver

## Main definitions

No new definitions. The power method uses the rows of a matrix power as
an approximate primal assignment after diagonal balancing.

## Main results

For a positive semidefinite matrix, the ratio of successive power traces
approximates the largest eigenvalue to relative error at most n/(p+1).
This elementary version uses a polynomial exponent rather than logarithmic
dependence on the dimension.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §11.7, numerical tolerance preceding (11.34). The trace-power
  estimate is auxiliary to implementing the optimization step omitted there.
-/

namespace BooleanAnalysis.GaussianSpace.MaxCut

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- A power trace is the corresponding moment sum of the eigenvalues.
**Proof sketch.** Conjugation preserves powers and traces, so diagonalize. -/
lemma trace_pow_spectral (h : A.IsHermitian) (p : ℕ) :
    (A ^ p).trace = ∑ i, h.eigenvalues i ^ p := by
  conv_lhs =>
    rw [h.spectral_theorem, ← map_pow, diagonal_pow, Unitary.conjStarAlgAut_apply,
      trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  simp

/-- Bound each term of the geometric sum below by the smaller endpoint
power, giving a polynomial bound on the weighted spectral deficit. -/
private lemma weighted_gap {x L : ℝ} (hx : 0 ≤ x) (hl : x ≤ L) (p : ℕ) :
    (p + 1 : ℝ) * (L * x ^ p - x ^ (p + 1)) ≤ L ^ (p + 1) := by
  calc
    _ = (∑ _i ∈ Finset.range (p + 1), x ^ p) * (L - x) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one, pow_succ]
      ring
    _ ≤ (∑ i ∈ Finset.range (p + 1), L ^ i * x ^ (p + 1 - 1 - i)) * (L - x) := by
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hl)
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      simpa only [Nat.add_sub_cancel, ← pow_add, Nat.add_sub_of_le hi'] using
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hl i) (pow_nonneg hx (p - i))
    _ ≤ _ := by rw [geom_sum₂_mul]; exact sub_le_self _ (pow_nonneg hx _)

/-- A maximum eigenvalue L of a positive semidefinite matrix satisfies
(p+1) L tr(Aᵖ) ≤ (p+1+n) tr(Aᵖ⁺¹).

**Proof sketch.** Each eigenvalue contributes at most L^(p+1) to the
scaled deficit. The next trace includes this maximum term. -/
lemma trace_power_gap (h : A.PosSemidef) (j : ι)
    (hj : ∀ i, h.1.eigenvalues i ≤ h.1.eigenvalues j) (p : ℕ) :
    (p + 1 : ℝ) * h.1.eigenvalues j * (A ^ p).trace ≤
      (p + 1 + Fintype.card ι : ℝ) * (A ^ (p + 1)).trace := by
  rw [trace_pow_spectral h.1, trace_pow_spectral h.1]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    weighted_gap (h.eigenvalues_nonneg i) (hj i) p)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hs
  have hmax := Finset.single_le_sum (f := fun i => h.1.eigenvalues i ^ (p + 1))
    (fun i _ => pow_nonneg (h.eigenvalues_nonneg i) _) (Finset.mem_univ j)
  linarith only [hs.trans (mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg _))]

/-- A scalar upper bound on the powered spectrum bounds the matrix
power in the semidefinite order.
**Proof sketch.** Conjugate the diagonal matrix of nonnegative gaps. -/
lemma spectral_power_slack {L : ℝ} (h : A.IsHermitian) (p : ℕ)
    (hL : ∀ i, h.eigenvalues i ^ p ≤ L) : (L • (1 : Matrix ι ι ℝ) - A ^ p).PosSemidef := by
  let D : Matrix ι ι ℝ := diagonal fun i => L - h.eigenvalues i ^ p
  have hd : D.PosSemidef := posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (hL i)
  let C := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) h.eigenvectorUnitary
  have hC : (C D).PosSemidef := hd.mul_mul_conjTranspose_same _
  have hDeq : D = L • (1 : Matrix ι ι ℝ) - diagonal ((RCLike.ofReal ∘ h.eigenvalues) ^ p) := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_sub]
    simp [D]
  rw [hDeq, map_sub, map_smul, map_one, ← diagonal_pow, map_pow,
    show C _ = A from h.spectral_theorem.symm] at hC
  exact hC

/-- A spectral upper bound also bounds the score of every assignment
matrix, scaled by its squared Frobenius norm.
**Proof sketch.** Multiply the spectral slack on both sides by the
assignment and its adjoint, then take the nonnegative trace. -/
lemma trace_score_le {L : ℝ} (h : A.IsHermitian)
    (hL : ∀ i, h.eigenvalues i ≤ L) (V : Matrix ι ι ℝ) :
    (A * (V * Vᴴ)).trace ≤ L * (V * Vᴴ).trace := by
  have hs := spectral_power_slack h 1 (L := L) (by simpa using hL)
  rw [pow_one] at hs
  have ht := (hs.conjTranspose_mul_mul_same V).trace_nonneg
  rw [trace_mul_cycle, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    trace_sub, trace_smul, smul_eq_mul, trace_mul_comm (V * Vᴴ)] at ht
  exact sub_nonneg.mp ht

/-- The normalized p-th matrix power competes with every Gram matrix of
equal trace, with multiplicative loss at most 1 + n/(p+1).

**Proof sketch.** The score of the competing Gram matrix is bounded by
its trace times the largest eigenvalue. Eliminate that eigenvalue using
the trace-power gap estimate. No division by a trace is necessary. -/
theorem trace_power_competes [Nonempty ι] (h : A.PosSemidef)
    (V : Matrix ι ι ℝ) (p : ℕ) :
    (p + 1 : ℝ) * (A * (V * Vᴴ)).trace * (A ^ p).trace ≤
      (p + 1 + Fintype.card ι : ℝ) * (A ^ (p + 1)).trace * (V * Vᴴ).trace := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ h.1.eigenvalues
    Finset.univ_nonempty
  have hmax := fun i => hj i (Finset.mem_univ i)
  have hs := trace_score_le h.1 hmax V
  have hg := trace_power_gap h j hmax p
  have ht : 0 ≤ (A ^ p).trace := (h.pow p).trace_nonneg
  calc
    _ ≤ (p + 1 : ℝ) * (h.1.eigenvalues j * (V * Vᴴ).trace) * (A ^ p).trace :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) ht
    _ = (p + 1 : ℝ) * h.1.eigenvalues j * (A ^ p).trace * (V * Vᴴ).trace := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hg (posSemidef_self_mul_conjTranspose _).trace_nonneg

/-- Every entry of a positive semidefinite matrix power is bounded in
absolute value by the corresponding power of a spectral upper bound.

**Proof sketch.** The sum of squared entries of a row of Aᵖ is a diagonal
entry of A²ᵖ, bounded by the spectral slack at exponent 2p. -/
lemma abs_pow_entry_le {L : ℝ} (h : A.PosSemidef)
    (hL : ∀ i, h.1.eigenvalues i ≤ L) (p : ℕ) (i j : ι) :
    |(A ^ p) i j| ≤ L ^ p := by
  have hl₀ := (h.eigenvalues_nonneg i).trans (hL i)
  have hs := spectral_power_slack h.1 (p + p) (L := L ^ (p + p))
    (fun r => pow_le_pow_left₀ (h.eigenvalues_nonneg r) (hL r) _)
  have hd := hs.diag_nonneg (i := i)
  simp only [sub_apply, smul_apply, one_apply_eq, smul_eq_mul, mul_one, pow_add,
    Matrix.mul_apply, sub_nonneg] at hd
  have he (r : ι) : (A ^ p) r i = (A ^ p) i r := by
    simpa using (h.1.pow p).apply i r
  simp_rw [he, ← sq] at hd
  have hx := (Finset.single_le_sum (f := fun r => ((A ^ p) i r) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hd
  exact le_of_sq_le_sq (by simpa [sq_abs] using hx) (pow_nonneg hl₀ _)

/-! ### Effect of transferring a diagonal increment -/

/-- Inserting one diagonal unit into a product selects one intermediate index. -/
private lemma sandwich_single (P Q : Matrix ι ι ℝ) (x y i : ι) (d : ℝ) :
    (P * single i i d * Q) x y = P x i * d * Q i y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [mul_single_apply_same]
  · intro j _ hj
    rw [mul_single_apply_of_ne _ _ _ _ _ hj, zero_mul]
  · simp

/-- One diagonal increment between powers costs at most twice the
increment times the corresponding spectral scale. -/
private lemma sandwich_bound {P Q : Matrix ι ι ℝ} {X Y d : ℝ}
    (hP : ∀ x y, |P x y| ≤ X) (hQ : ∀ x y, |Q x y| ≤ 2 * Y)
    (hd : 0 ≤ d) (x y i : ι) :
    |(P * single i i d * Q) x y| ≤ 2 * d * (X * Y) := by
  rw [sandwich_single, abs_mul, abs_mul, abs_of_nonneg hd]
  have h := mul_le_mul (mul_le_mul_of_nonneg_right (hP x i) hd) (hQ i y)
    (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans (hP x i)) hd)
  linarith

/-- Moving a small diagonal increment from one entry to another perturbs
each mixed product of powers by at most a linear relative error on the
spectral scale.

**Proof sketch.** Expand the first perturbed factor. The unchanged part
uses the induction hypothesis, and the two new terms each select a single
intermediate index. The small-step bound keeps the remaining perturbed
power within twice the spectral scale. -/
lemma transfer_mixed_bound {L d : ℝ} (h : A.PosSemidef)
    (hL : ∀ i, h.1.eigenvalues i ≤ L) (hL₁ : 1 ≤ L) (hd : 0 ≤ d)
    (u v : ι) (m : ℕ) (hm : 4 * m * d ≤ 1) (j : ℕ) (x y : ι) :
    let B := A + single u u d - single v v d
    |(A ^ j * B ^ m) x y - (A ^ (j + m)) x y| ≤ 4 * m * d * L ^ (j + m) := by
  let B := A + single u u d - single v v d
  have hL₀ : 0 ≤ L := zero_le_one.trans hL₁
  induction m generalizing j x y with
  | zero => simp
  | succ m ih =>
    push_cast at hm
    have hm' : 4 * m * d ≤ 1 := by linarith
    have hB (i l : ι) : |(B ^ m) i l| ≤ 2 * L ^ m := by
      have hdiff : |(B ^ m) i l - (A ^ m) i l| ≤ 4 * m * d * L ^ m := by
        simpa only [pow_zero, one_mul, zero_add] using ih hm' 0 i l
      rw [abs_le] at hdiff ⊢
      have ha := abs_le.mp (abs_pow_entry_le h hL m i l)
      constructor <;> linarith [mul_le_mul_of_nonneg_right hm' (pow_nonneg hL₀ m)]
    have hs := sandwich_bound (abs_pow_entry_le h hL j) hB hd x y
    have hexp : A ^ j * B ^ (m + 1) =
        A ^ (j + 1) * B ^ m + A ^ j * single u u d * B ^ m -
          A ^ j * single v v d * B ^ m := by
      rw [pow_succ' B, ← Matrix.mul_assoc, pow_succ]
      conv_lhs => arg 1; arg 2; unfold B
      rw [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul]
    change |(A ^ j * B ^ (m + 1)) x y - _| ≤ _
    rw [hexp, sub_apply, add_apply, show j + (m + 1) = j + 1 + m by omega]
    push_cast
    have hscale : L ^ j * L ^ m ≤ L ^ (j + 1 + m) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hL₁ (by omega)
    have hdscale := mul_le_mul_of_nonneg_left hscale hd
    have hi := abs_le.mp (ih hm' (j + 1) x y)
    rw [abs_le]
    constructor <;> linarith only [hi, abs_le.mp (hs u), abs_le.mp (hs v), hdscale]

/-- The trace change when moving one unit between diagonal entries
is the difference of the corresponding mixed diagonal entries. -/
private lemma transfer_trace_step (A : Matrix ι ι ℝ) (u v : ι) (d : ℝ) (j m : ℕ) :
    let B := A + single u u d - single v v d
    (A ^ j * B ^ (m + 1)).trace = (A ^ (j + 1) * B ^ m).trace +
      d * ((A ^ j * B ^ m) u u - (A ^ j * B ^ m) v v) := by
  intro B
  rw [pow_succ B, ← Matrix.mul_assoc]
  conv_lhs => arg 1; arg 2; unfold B
  rw [Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, trace_mul_single,
    trace_mul_single, trace_mul_cycle, ← pow_succ', op_smul_eq_mul, op_smul_eq_mul]
  ring

/-- Moving d from a high diagonal of Aᵖ to a low one decreases the next
trace by the diagonal gap times (p+1)d, up to a quadratic error.

**Proof sketch.** Replace the p+1 factors one at a time under the trace.
Cyclicity expresses each change by two diagonal entries. The mixed-power
bound controls the error in comparing these entries with those of Aᵖ. -/
theorem transfer_trace_bound {L d : ℝ} (h : A.PosSemidef)
    (hL : ∀ i, h.1.eigenvalues i ≤ L) (hL₁ : 1 ≤ L) (hd : 0 ≤ d)
    (u v : ι) (p : ℕ) (hp : 4 * p * d ≤ 1) :
    let B := A + single u u d - single v v d
    (B ^ (p + 1)).trace ≤ (A ^ (p + 1)).trace +
      (p + 1 : ℝ) * d * ((A ^ p) u u - (A ^ p) v v + 8 * p * d * L ^ p) := by
  intro B
  let gap := (A ^ p) u u - (A ^ p) v v + 8 * p * d * L ^ p
  suffices ∀ m j : ℕ, j + m = p + 1 →
      (A ^ j * B ^ m).trace ≤ (A ^ (p + 1)).trace + m * d * gap by
    simpa only [pow_zero, one_mul, Nat.cast_add, Nat.cast_one] using this (p + 1) 0 (by omega)
  intro m
  induction m with
  | zero => intro j hj; simp [show j = p + 1 by omega]
  | succ m ih =>
    intro j hj
    have heq : j + m = p := by omega
    have hmd : 4 * m * d ≤ 4 * p * d :=
      mul_le_mul_of_nonneg_right (by gcongr; omega) hd
    have hdiag (i : ι) : |(A ^ j * B ^ m) i i - (A ^ p) i i| ≤ 4 * p * d * L ^ p := by
      have hm := transfer_mixed_bound h hL hL₁ hd u v m (hmd.trans hp) j i i
      rw [heq] at hm
      exact hm.trans (mul_le_mul_of_nonneg_right hmd (pow_nonneg (by linarith) _))
    have hdiff : (A ^ j * B ^ m) u u - (A ^ j * B ^ m) v v ≤ gap := by
      dsimp only [gap]
      linarith only [abs_le.mp (hdiag u), abs_le.mp (hdiag v)]
    rw [show (A ^ j * B ^ (m + 1)).trace = _ from transfer_trace_step A u v d j m]
    push_cast
    linarith only [ih (j + 1) (by omega), mul_le_mul_of_nonneg_left hdiff hd]

/-- A largest eigenvalue raised to any natural power is bounded by
the corresponding trace. -/
lemma eigenvalue_pow_le_trace (h : A.PosSemidef) (j : ι) (p : ℕ) :
    h.1.eigenvalues j ^ p ≤ (A ^ p).trace := by
  rw [trace_pow_spectral h.1]
  exact Finset.single_le_sum (f := fun i => h.1.eigenvalues i ^ p)
    (fun i _ => pow_nonneg (h.eigenvalues_nonneg i) _) (Finset.mem_univ j)

/-- A power trace grows by at most a spectral upper bound in one step. -/
lemma trace_pow_succ_le (h : A.PosSemidef) {L : ℝ}
    (hL : ∀ i, h.1.eigenvalues i ≤ L) (p : ℕ) :
    (A ^ (p + 1)).trace ≤ L * (A ^ p).trace := by
  rw [trace_pow_spectral h.1, trace_pow_spectral h.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (hL i) (pow_nonneg (h.eigenvalues_nonneg i) _)

/-- If two diagonal entries of Aᵖ differ by at least 2ε times its trace,
a transfer of size d decreases the potential tr(Aᵖ⁺¹) by a fraction at
least dε/L, where L bounds the largest eigenvalue.

**Proof sketch.** The step size makes the quadratic remainder at most
half the diagonal gap. The largest eigenvalue to the p-th power is no
larger than tr(Aᵖ), which in turn controls the potential one degree higher. -/
theorem transfer_decreases {L d ε : ℝ} (h : A.PosSemidef)
    (hL : ∀ i, h.1.eigenvalues i ≤ L) (hL₁ : 1 ≤ L)
    (hdiag : ∃ i, 1 ≤ A i i)
    (hd : 0 ≤ d) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (u v : ι)
    (p : ℕ) (hp : 8 * p * d ≤ ε)
    (hgap : 2 * ε * (A ^ p).trace ≤ (A ^ p) v v - (A ^ p) u u) :
    let B := A + single u u d - single v v d
    (B ^ (p + 1)).trace ≤ (1 - d * ε / L) * (A ^ (p + 1)).trace := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ h.1.eigenvalues
    ⟨u, Finset.mem_univ _⟩
  let M := h.1.eigenvalues j
  have hM : ∀ i, h.1.eigenvalues i ≤ M := fun i => hj i (Finset.mem_univ _)
  obtain ⟨i, hi⟩ := hdiag
  have hM₁ : 1 ≤ M := by
    have hb := abs_pow_entry_le h hM 1 i i
    rw [pow_one, pow_one] at hb
    exact hi.trans ((le_abs_self _).trans hb)
  intro B
  have ht := transfer_trace_bound h hM hM₁ hd u v p (by linarith)
  have he := mul_le_mul hp (eigenvalue_pow_le_trace h j p)
    (pow_nonneg (h.eigenvalues_nonneg j) p) hε
  have hstep : (B ^ (p + 1)).trace ≤ (A ^ (p + 1)).trace - d * ε * (A ^ p).trace := by
    refine ht.trans ?_
    have hh : (A ^ p) u u - (A ^ p) v v + 8 * p * d * M ^ p ≤ -ε * (A ^ p).trace :=
      by linarith only [he, hgap]
    have hn := mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hd)
      (mul_nonneg hε (h.pow p).trace_nonneg)
    linarith only [mul_le_mul_of_nonneg_left hh
      (show 0 ≤ (p + 1 : ℝ) * d by positivity), hn]
  refine hstep.trans ?_
  have hg := mul_le_mul_of_nonneg_left (trace_pow_succ_le h hL p) (mul_nonneg hd hε)
  have hl : 0 < L := by linarith
  field_simp
  linarith only [hg]

end BooleanAnalysis.GaussianSpace.MaxCut
