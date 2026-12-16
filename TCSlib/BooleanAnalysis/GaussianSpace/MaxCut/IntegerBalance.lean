/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.PowerScore

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Integer arithmetic for Max-Cut diagonal balancing

## Main definitions

The solver keeps a common positive denominator for all shifted matrices.
The diagonal and power tests use integer arithmetic exclusively.

## Main results

For inverse tolerance t, a polynomial scale suffices for the matrix powers,
the integer output grid, and the number of diagonal adjustments.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §11.7, (SDP) and the numerical tolerance preceding (11.34).
  The integer balancing scheme implements the omitted numerical step.
-/

namespace BooleanAnalysis.GaussianSpace.MaxCut.IntegerBalance

open Matrix Hypercontractivity

variable {n t q : ℕ}

/-- Both the half exponent and the output resolution are 128(n+1)³t. -/
def scale (n t : ℕ) : ℕ := 128 * (n + 1) ^ 3 * t

/-- The common scale grows cubically in the dimension. -/
lemma scale_eq (n t : ℕ) : scale n t = 128 * (n + 1) ^ 3 * t := rfl

/-- Use an initial diagonal of 4(n+1). -/
def shift (n : ℕ) : ℕ := 4 * (n + 1)

/-- The shift leaves room for transfers of two units per coordinate. -/
lemma shift_eq (n : ℕ) : shift n = 4 * (n + 1) := rfl

/-- The reciprocal step size for half exponent q. -/
def denominator (q : ℕ) : ℕ := 16 * q * q

/-- The reciprocal step size is 16q². -/
lemma denominator_eq (q : ℕ) : denominator q = 16 * q * q := rfl

/-- The number of transfers, allowing idling once the diagonal is balanced. -/
def rounds (n q : ℕ) : ℕ :=
  denominator q * q * (shift n + 2) * (n + shift n * (q + q + 1))

/-- Each batch offsets one binary digit of the initial potential bound. -/
lemma rounds_eq (n q : ℕ) : rounds n q =
    denominator q * q * (shift n + 2) * (n + shift n * (q + q + 1)) := rfl

private lemma shift_lower (n : ℕ) : 2 * (n : ℝ) + 2 ≤ shift n := by
  rw [shift_eq]
  push_cast
  linarith

private lemma scale_large (ht : 0 < t) (hq : q = scale n t) :
    n * (shift n + 1 : ℝ) ≤ (q + q : ℕ) + (1 : ℝ) ∧ 4 * (n : ℝ) < q := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rw [hq, scale_eq, shift_eq]
  push_cast
  have h := mul_le_mul_of_nonneg_left ht'
    (show 0 ≤ 128 * ((n : ℝ) + 1) ^ 3 by positivity)
  constructor <;> linarith [sq_nonneg (n : ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3,
    Nat.cast_nonneg (α := ℝ) n]

/-- The power and rounding error bounds together cost at most 2/t.
**Proof sketch.** Enlarge the denominator of the first reciprocal estimate
down to q and bound both numerators by the cubic scale without t. -/
private lemma scale_error (ht : 0 < t) (hq : q = scale n t) :
    (n : ℝ) ^ 2 * (shift n + 2 : ℝ) / ((q + q : ℕ) + (1 : ℝ)) +
      (n * (shift n : ℝ) + 1) * (18 * n * (q : ℝ)⁻¹) ≤ 2 / (t : ℝ) := by
  have hpos : 0 < (q : ℝ) := (by linarith [Nat.cast_nonneg (α := ℝ) n,
    (scale_large ht hq).2])
  have hnum : (n : ℝ) ^ 2 * (shift n + 2 : ℝ) +
      (n * (shift n : ℝ) + 1) * (18 * n) ≤ 2 * (128 * ((n : ℝ) + 1) ^ 3) := by
    rw [shift_eq]
    push_cast
    linarith [sq_nonneg (n : ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3,
      Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ (n : ℝ) ^ 2 * (shift n + 2 : ℝ) / q +
        (n * (shift n : ℝ) + 1) * (18 * n * (q : ℝ)⁻¹) := by
      gcongr
      push_cast
      linarith
    _ ≤ _ := by
      rw [← mul_assoc, ← div_eq_mul_inv, ← add_div]
      apply (div_le_div_iff₀ hpos (by positivity : (0 : ℝ) < t)).mpr
      refine (mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg t)).trans_eq ?_
      rw [hq, scale_eq]
      push_cast
      ring

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

/-- One balancing round with denominator m times 16q². A large gap moves m
integer units from the high diagonal to the low diagonal, and a balanced
iterate stays fixed. The choice among violating pairs is immaterial. -/
def Step (m q : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  let P := A ^ (q + q)
  (B = A ∧ ∀ u v, (q : ℤ) * (P v v - P u u) ≤ 2 * P.trace) ∨
    ∃ u v, 2 * P.trace < (q : ℤ) * (P v v - P u u) ∧
      B = A + single u u (m : ℤ) - single v v (m : ℤ)

/-- A step either idles with all gaps small or makes a transfer along
a violating pair of diagonal entries. -/
lemma step_iff (m q : ℕ) (A B : Mat n) :
    Step m q A B ↔
      (B = A ∧ ∀ u v, (q : ℤ) * ((A ^ (q + q)) v v - (A ^ (q + q)) u u) ≤
        2 * (A ^ (q + q)).trace) ∨
      ∃ u v, 2 * (A ^ (q + q)).trace <
        (q : ℤ) * ((A ^ (q + q)) v v - (A ^ (q + q)) u u) ∧
        B = A + single u u (m : ℤ) - single v v (m : ℤ) := Iff.rfl

private noncomputable def liftMatrix (c : ℝ) (A : Mat n) :
    Matrix (Fin n) (Fin n) ℝ := c • (Int.castRingHom ℝ).mapMatrix A

private lemma lift_pow (c : ℝ) (A : Mat n) (p : ℕ) :
    liftMatrix c A ^ p = liftMatrix (c ^ p) (A ^ p) := by
  rw [liftMatrix, smul_pow, ← map_pow, liftMatrix]

private lemma lift_entry (c : ℝ) (A : Mat n) (i j : Fin n) :
    liftMatrix c A i j = c * A i j := rfl

private lemma lift_trace (c : ℝ) (A : Mat n) :
    (liftMatrix c A).trace = c * A.trace := by
  change ∑ i, liftMatrix c A i i = c * ((∑ i, A i i : ℤ) : ℝ)
  simp only [lift_entry, Int.cast_sum, Finset.mul_sum]

/-- The integer comparison and the normalized diagonal test agree.
**Proof sketch.** Divide by the positive scale q and multiply by the
positive common power of the normalization factor. -/
private lemma lift_gap {c : ℝ} (hc : 0 < c) (hq : 0 < q) (A : Mat n) (u v : Fin n) :
    let X := liftMatrix c A ^ (q + q)
    X v v - X u u ≤ 2 * (q : ℝ)⁻¹ * X.trace ↔
      (q : ℤ) * ((A ^ (q + q)) v v - (A ^ (q + q)) u u) ≤ 2 * (A ^ (q + q)).trace := by
  dsimp only
  rw [lift_pow, lift_entry, lift_entry, lift_trace]
  have hcast : (q : ℤ) * ((A ^ (q + q)) v v - (A ^ (q + q)) u u) ≤
      2 * (A ^ (q + q)).trace ↔
      (q : ℝ) * (((A ^ (q + q)) v v : ℝ) - (A ^ (q + q)) u u) ≤
        2 * ((A ^ (q + q)).trace : ℝ) := by norm_cast
  rw [hcast, ← mul_sub, mul_left_comm (2 * (q : ℝ)⁻¹),
    mul_le_mul_iff_right₀ (pow_pos hc _)]
  field_simp

private lemma lift_transfer {m : ℕ} {c : ℝ} (hc : c * m = (denominator q : ℝ)⁻¹)
    (A : Mat n) (u v : Fin n) :
    liftMatrix c (A + single u u (m : ℤ) - single v v (m : ℤ)) =
      liftMatrix c A + single u u (denominator q : ℝ)⁻¹ -
        single v v (denominator q : ℝ)⁻¹ := by
  simp only [liftMatrix, map_sub, map_add, RingHom.mapMatrix_apply, Matrix.map_single,
    smul_sub, smul_add, Matrix.smul_single, smul_eq_mul]
  simp only [Int.coe_castRingHom, Int.cast_natCast, hc]


/-- After the prescribed number of integer transfers the normalized power
has nearly equal diagonal entries.
**Proof sketch.** Convert the integer comparisons and updates to their
real counterparts. The batch size and grid step satisfy the contraction
hypotheses exactly, so the real balancing theorem applies. -/
private lemma integer_balance [NeZero n] {G : WeightedDigraph (Fin n)} (hG : IsValid G)
    (ht : 0 < t) (hq : q = scale n t) {m : ℕ} {c : ℝ} (hc : 0 < c)
    (hcm : c * m = (denominator q : ℝ)⁻¹)
    (X : ℕ → Mat n)
    (hi : ShiftBound G (shift n) (q + q) (liftMatrix c (X 0)))
    (hs : ∀ j, Step m q (X j) (X (j + 1))) :
    let A := liftMatrix c (X (rounds n q))
    ShiftBound G (shift n) (q + q) A ∧ ∀ i j,
      (A ^ (q + q)) j j - (A ^ (q + q)) i i ≤ 2 * (q : ℝ)⁻¹ * (A ^ (q + q)).trace := by
  have hq₀ : 0 < q := by rw [hq, scale_eq]; positivity
  have hden : 0 < denominator q := by rw [denominator_eq]; positivity
  have inv_mem (a : ℕ) (ha : 0 < a) : (a : ℝ)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast ha)⟩
  rw [rounds_eq]
  apply balance_after_steps hG (shift_lower n) (scale_large ht hq).1
    (inv_mem _ hden) (inv_mem _ hq₀) _ _ (fun j => liftMatrix c (X j)) hi
  · intro j
    rcases (step_iff ..).mp (hs j) with ⟨he, hb⟩ | ⟨u, v, hg, he⟩
    · exact Or.inl ⟨congrArg _ he, fun u v => (lift_gap hc hq₀ _ u v).mpr (hb u v)⟩
    · right
      refine ⟨u, v, lt_of_not_ge (fun h => hg.not_ge ((lift_gap hc hq₀ _ u v).mp h)), ?_⟩
      rw [he, lift_transfer hcm]
  · rw [denominator_eq]
    push_cast
    field_simp
    linarith
  · push_cast
    field_simp
    exact le_rfl


/-- The last scaling and division can be checked over the integers.
**Proof sketch.** Multiplication by the common positive denominator
preserves both the maximum and all entrywise rounding inequalities. -/
private lemma lift_grid {P : Mat n} {M : ℤ} {c : ℝ} (hc : 0 < c)
    (V : Fin n → Fin n → ℤ) (hmax : ∀ i j, |P i j| ≤ M)
    (hatt : ∃ i j, |P i j| = M)
    (hv : ∀ i j, |(q : ℤ) * P i j - M * V i j| ≤ M) :
    (∀ i j, |liftMatrix c P i j| ≤ c * M) ∧
    (∃ i j, |liftMatrix c P i j| = c * M) ∧
    (∀ i j, |q * liftMatrix c P i j - c * M * V i j| ≤ c * M) := by
  simp only [lift_entry, abs_mul, abs_of_pos hc]
  refine ⟨fun i j => mul_le_mul_of_nonneg_left (by exact_mod_cast hmax i j) hc.le, ?_, ?_⟩
  · obtain ⟨i, j, hij⟩ := hatt
    exact ⟨i, j, congrArg (c * ·) (by exact_mod_cast hij)⟩
  · intro i j
    rw [mul_left_comm (q : ℝ) c, mul_assoc c, ← mul_sub, abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv i j) hc.le

/-- An integer trajectory computes a 1/t-accurate SDP assignment after the
specified polynomial number of rounds. [OD14, §11.7, (SDP), explicit tolerance]
The input graph weights have denominator m. The initial diagonal is m
times the reciprocal step size times the prescribed shift, and the output
rows approximate the scaled half power within one integer unit.

**Proof sketch.** Divide every iterate by the same denominator, so the
diagonal correction has the required size. Apply the balancing estimate
and the rounded score theorem. The cubic scale absorbs both errors. -/
theorem integer_solver_correct [NeZero n] {G : WeightedDigraph (Fin n)} (hG : IsValid G)
    (ht : 0 < t) (hq : q = scale n t) {m : ℕ} (hm : 0 < m)
    (X : ℕ → Mat n)
    (hoff : ∀ i j, i ≠ j → (X 0 i j : ℝ) = -(m : ℝ) * denominator q * G.edgeWeight i j)
    (hdiag : ∀ i, X 0 i i = (m : ℤ) * denominator q * shift n)
    (hs : ∀ j, Step m q (X j) (X (j + 1)))
    (V : Fin n → Fin n → ℤ) {M : ℤ}
    (hmax : ∀ i j, |(X (rounds n q) ^ q) i j| ≤ M)
    (hatt : ∃ i j, |(X (rounds n q) ^ q) i j| = M)
    (hv : ∀ i j, |(q : ℤ) * (X (rounds n q) ^ q) i j - M * V i j| ≤ M) :
    ∃ U : Fin n → EuclideanSpace ℝ (Fin n), IsSDPAssignment U ∧
      (∀ i, ∃ c : ℝ, 0 < c ∧ ∀ j, U i j = c * V i j) ∧
      sdpOptimum G - 1 / t ≤ sdpValue G U := by
  have hq₀ : 0 < q := by rw [hq, scale_eq]; positivity
  have hden : 0 < denominator q := by rw [denominator_eq]; positivity
  let c := ((m : ℝ) * denominator q)⁻¹
  have hc : 0 < c := by dsimp only [c]; positivity
  have hcm : c * m = (denominator q : ℝ)⁻¹ := by dsimp only [c]; field_simp
  have hi : ShiftBound G (shift n) (q + q) (liftMatrix c (X 0)) := by
    refine initial_shift_bound hG (by linarith [shift_lower n]) ?_ ?_
    · intro i j hij
      rw [lift_entry, hoff i j hij]
      dsimp only [c]
      field_simp
    · intro i
      rw [lift_entry, hdiag]
      push_cast
      dsimp only [c]
      field_simp
  obtain ⟨hb, hgap⟩ := integer_balance hG ht hq hc hcm X hi hs
  obtain ⟨h1, h2, h3⟩ := lift_grid (pow_pos hc q) V hmax hatt hv
  rw [← lift_pow] at h1 h2 h3
  obtain ⟨U, hU, hnorm, hscore⟩ := hb.integer_score hG (shift_lower n) (scale_large ht hq).1
    (by rw [← div_eq_mul_inv]; exact (div_lt_one (by positivity)).mpr (scale_large ht hq).2)
    (fun i j => hgap j i) q (by rw [mul_inv_cancel₀ (by positivity)]) V h1 h2 h3
  exact ⟨U, hU, hnorm, by linarith only [hscore.trans (scale_error ht hq),
    show (2 : ℝ) / t = 2 * (1 / t) by ring]⟩

end BooleanAnalysis.GaussianSpace.MaxCut.IntegerBalance
