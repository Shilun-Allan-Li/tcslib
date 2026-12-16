/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.Balance
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.SDP

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# From a balanced power to an approximate Max-Cut SDP assignment

## Main definitions

The score of a shifted matrix is evaluated against a Gram matrix using
the ordinary matrix trace.

## Main results

For unit rows the score is an affine function of the Max-Cut SDP value.
Near balance of the diagonal of an even power lets us normalize the rows
of the half power without losing much of this score.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §11.7, (SDP) and the numerical tolerance preceding (11.34).
  These error estimates implement the omitted optimization step.
-/

namespace BooleanAnalysis.GaussianSpace.MaxCut

open Matrix Hypercontractivity

variable {n p : ℕ} {G : WeightedDigraph (Fin n)} {A : Matrix (Fin n) (Fin n) ℝ}
  {K : ℝ}

private abbrev rows (V : Fin n → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => V i j

/-- The Gram matrix of a family of rows records their inner products. -/
private lemma gram_rows (V : Fin n → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    (rows V * (rows V)ᴴ) i j = inner ℝ (V i) (V j) := by
  simp only [Matrix.mul_apply, rows, of_apply, conjTranspose_apply, star_trivial,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma gram_trace (V : Fin n → EuclideanSpace ℝ (Fin n)) (hV : IsSDPAssignment V) :
    (rows V * (rows V)ᴴ).trace = n := by
  change ∑ i, (rows V * (rows V)ᴴ) i i = _
  simp only [gram_rows, real_inner_self_eq_norm_sq, hV _, one_pow]
  simp

/-- On any test matrix the shifted score splits into the diagonal
contribution and the negative edge-weight average. -/
private lemma split_score (h : ShiftBound G K p A) (hG : IsValid G)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (A * X).trace = ∑ i, A i i * X i i - ∑ i, ∑ j, G.edgeWeight i j * X j i := by
  change (∑ i, (A * X) i i) = _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => G.edgeWeight i j * X j i) (Finset.mem_univ i),
    hG.2.2.2, zero_mul, zero_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h.off i j (Finset.mem_erase.mp hj).1.symm, neg_mul]

/-- A unit assignment has shifted score nK − 1 + 2 SDP.
[OD14, §11.7, (SDP), shifted trace form]
**Proof sketch.** Unit diagonal gives nK. Rewrite each off-diagonal
inner product as one minus twice its SDP contribution and sum. -/
private lemma shifted_score (h : ShiftBound G K p A) (hG : IsValid G)
    (V : Fin n → EuclideanSpace ℝ (Fin n)) (hV : IsSDPAssignment V) :
    (A * (rows V * (rows V)ᴴ)).trace = n * K - 1 + 2 * sdpValue G V := by
  rw [split_score h hG, sdpValue.eq_def]
  simp only [gram_rows, real_inner_self_eq_norm_sq, hV _, one_pow, mul_one]
  rw [show (∑ i, A i i) = _ from h.mean]
  simp_rw [← mul_div_assoc, ← Finset.sum_div, mul_sub, mul_one,
    Finset.sum_sub_distrib]
  have hsymm : (∑ i, ∑ j, G.edgeWeight i j * inner ℝ (V j) (V i)) =
      ∑ i, ∑ j, G.edgeWeight i j * inner ℝ (V i) (V j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (G.edgeWeight i j * ·) (real_inner_comm _ _)
  rw [hsymm, hG.2.2.1]
  ring


/-- The absolute sum of the shifted entries is nK+1.
**Proof sketch.** The diagonal is nonnegative, and negating the
off-diagonal entries recovers the normalized edge weights. -/
private lemma shift_mass (h : ShiftBound G K p A) (hG : IsValid G) :
    ∑ i, ∑ j, |A i j| = n * K + 1 := by
  rw [← h.mean, ← hG.2.2.1]
  change _ = (∑ i, A i i) + _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (G.edgeWeight i) (Finset.mem_univ i),
    hG.2.2.2, zero_add, abs_of_nonneg h.psd.diag_nonneg]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h.off i j (Finset.mem_erase.mp hj).1.symm, abs_neg, abs_of_nonneg (hG.1 _ _)]

/-- Entrywise approximation to the scaled power controls the shifted score.
**Proof sketch.** Expand the trace and weight each individual error by the
absolute value of the corresponding shifted entry. -/
private lemma score_error (h : ShiftBound G K p A) (hG : IsValid G)
    (X : Matrix (Fin n) (Fin n) ℝ) {r : ℝ}
    (he : ∀ i j, |n * (A ^ p) i j - (A ^ p).trace * X i j| ≤ r) :
    n * (A ^ (p + 1)).trace - (A ^ p).trace * (A * X).trace ≤ (n * K + 1) * r := by
  rw [pow_succ', ← shift_mass h hG]
  change n * (∑ i, (A * A ^ p) i i) - (A ^ p).trace * (∑ i, (A * X) i i) ≤ _
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hb := mul_le_mul_of_nonneg_left (he j i) (abs_nonneg (A i j))
  rw [← abs_mul] at hb
  exact le_trans (by ring_nf; exact le_rfl) ((le_abs_self _).trans hb)

/-- The trace power competes with the optimal assignment at additive
cost n²(K+2)/(p+1), in units of its trace.
**Proof sketch.** Apply the spectral power estimate to an attained SDP
optimizer. Bound the next trace by the common spectral cap. -/
private lemma power_score_opt [NeZero n] (h : ShiftBound G K p A) (hG : IsValid G)
    (hK : 1 ≤ K) (hp : n * (K + 1) ≤ p + 1) :
    (n * K - 1 + 2 * sdpOptimum G) * (A ^ p).trace ≤ n * (A ^ (p + 1)).trace +
      (n ^ 2 * (K + 2) / (p + 1)) * (A ^ p).trace := by
  obtain ⟨V, hV, hopt⟩ := exists_sdp_optimizer G hG
  have ht := trace_power_competes h.psd (rows V) p
  rw [gram_trace V hV, shifted_score h hG V hV, hopt, Fintype.card_fin] at ht
  have hu := trace_pow_succ_le h.psd (h.spectral_bound hK hp) p
  field_simp
  linarith only [ht, mul_le_mul_of_nonneg_left hu (sq_nonneg (n : ℝ))]

/-- An assignment whose Gram matrix approximates the trace-normalized
power is near-optimal. [OD14, §11.7, (SDP), explicit power-method error]

**Proof sketch.** Compare the shifted scores of the optimizer, power,
and new assignment. The common diagonal term cancels, leaving twice the
objective loss times the positive power trace. -/
theorem ShiftBound.approximation [NeZero n] (h : ShiftBound G K p A) (hG : IsValid G)
    (hK : 2 * n + 2 ≤ K) (hp : n * (K + 1) ≤ p + 1)
    (U : Fin n → EuclideanSpace ℝ (Fin n)) (hU : IsSDPAssignment U) {b : ℝ}
    (he : ∀ i j, |n * (A ^ p) i j - (A ^ p).trace * inner ℝ (U i) (U j)| ≤
      b * (A ^ p).trace) :
    2 * (sdpOptimum G - sdpValue G U) ≤
      n ^ 2 * (K + 2) / (p + 1) + (n * K + 1) * b := by
  have hs := score_error h hG (rows U * (rows U)ᴴ) (r := b * (A ^ p).trace)
    (fun i j => by rw [gram_rows]; exact he i j)
  rw [shifted_score h hG U hU] at hs
  have ht : 0 < (A ^ p).trace := by
    have h1 := h.one_le hK hp
    have h2 := trace_pow_succ_le h.psd (h.spectral_bound (by linarith) hp) p
    exact pos_of_mul_pos_right (by linarith : 0 < (K + 2) * (A ^ p).trace) (by linarith)
  apply le_of_mul_le_mul_right _ ht
  linarith only [power_score_opt h hG (by linarith) hp, hs]


/-- The row of a half power, considered as a Euclidean vector. -/
private abbrev vectorRow (P : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (P i)

private lemma power_gram {q : ℕ} (h : A.IsHermitian) (i j : Fin n) :
    (A ^ (q + q)) i j = inner ℝ (vectorRow (A ^ q) i) (vectorRow (A ^ q) j) := by
  rw [← gram_rows]
  change _ = (A ^ q * (A ^ q)ᴴ) i j
  rw [(h.pow q).eq, pow_add]

/-- If the diagonal entries are pairwise close then each lies near the
average. This estimate avoids division by n. -/
private lemma diagonal_average (P : Matrix (Fin n) (Fin n) ℝ) {e : ℝ}
    (he : ∀ i j, P i i - P j j ≤ e) (i : Fin n) :
    |n * P i i - P.trace| ≤ n * e := by
  have hs := Finset.abs_sum_le_sum_abs (fun j => P i i - P j j) Finset.univ
  have ht := hs.trans (Finset.sum_le_sum fun j _ =>
    abs_sub_le_iff.mpr ⟨he i j, he j i⟩)
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using ht

/-- A relative bound for the squared norm implies the same relative
bound for the norm by factoring the difference of squares. -/
private lemma norm_from_square {x R b : ℝ} (hx : 0 ≤ x) (hR : 0 < R)
    (he : |x ^ 2 - R ^ 2| ≤ b * R ^ 2) : |x - R| ≤ b * R := by
  apply le_of_mul_le_mul_right _ hR
  calc
    _ ≤ |x - R| * (x + R) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |x ^ 2 - R ^ 2| := by rw [sq_sub_sq, abs_mul, abs_of_pos (by linarith : 0 < x + R), mul_comm]
    _ ≤ _ := he.trans_eq (by ring)

/-- The common scale of the half-power rows is the root mean square
of their lengths.
**Proof sketch.** Diagonal entries of the power are squared row lengths.
Apply the average bound and factor the difference of squares. -/
private lemma row_norms [NeZero n] {q : ℕ} (h : A.IsHermitian) {ε R : ℝ}
    (hR : 0 < R) (hT : (A ^ (q + q)).trace = n * R ^ 2)
    (hb : ∀ i j, (A ^ (q + q)) i i - (A ^ (q + q)) j j ≤
      2 * ε * (A ^ (q + q)).trace) (i : Fin n) :
    |‖vectorRow (A ^ q) i‖ - R| ≤ 2 * n * ε * R := by
  have hd := diagonal_average _ hb i
  rw [power_gram h i i, real_inner_self_eq_norm_sq, hT, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg n)] at hd
  apply norm_from_square (norm_nonneg _) hR
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos n) : 0 < (n : ℝ))
  exact hd.trans_eq (by ring)

/-- Coordinate errors of at most s give norm error at most ns. -/
private lemma coord_error (x y : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 ≤ s)
    (he : ∀ i, |x i - y i| ≤ s) : ‖x - y‖ ≤ n * s := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin n, s ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (he i) 2
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow (by decide) n)
        (sq_nonneg _)

/-- Normalizing a rounded row costs at most twice its rounding error
plus the original norm imbalance.
**Proof sketch.** The rounded row is nonzero by the reverse triangle
inequality. Rescale it to length R and use the triangle inequality. -/
private lemma normalize_row (x y : EuclideanSpace ℝ (Fin n)) {b R : ℝ}
    (hR : 0 < R) (hb : 2 * b < 1) (hx : |‖x‖ - R| ≤ b * R)
    (hy : ‖x - y‖ ≤ b * R) :
    0 < ‖y‖ ∧ ‖x - R • (‖y‖⁻¹ • y)‖ ≤ 3 * b * R := by
  have hnorm := abs_le.mp ((abs_norm_sub_norm_le x y).trans hy)
  have hpos : 0 < ‖y‖ := by nlinarith [abs_le.mp hx]
  refine ⟨hpos, (norm_sub_le_norm_sub_add_norm_sub x y _).trans ?_⟩
  have hunit : ‖(‖y‖⁻¹ : ℝ) • y‖ = 1 := by
    rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hpos.ne']
  have he : y - R • (‖y‖⁻¹ • y) = (‖y‖ - R) • (‖y‖⁻¹ • y) := by
    rw [sub_smul, smul_inv_smul₀ hpos.ne']
  rw [he, norm_smul, hunit, mul_one, Real.norm_eq_abs]
  have : |‖y‖ - R| ≤ 2 * b * R := abs_le.mpr (by constructor <;> linarith [abs_le.mp hx])
  linarith

/-- Close rows have close inner products at the common scale R.
**Proof sketch.** Change one endpoint at a time and apply Cauchy–Schwarz. -/
private lemma gram_error (x y u v : EuclideanSpace ℝ (Fin n)) {R b : ℝ} (hR : 0 < R)
    (hu : ‖u‖ = 1) (hy : ‖y‖ ≤ 2 * R)
    (hx' : ‖x - R • u‖ ≤ 3 * b * R) (hy' : ‖y - R • v‖ ≤ 3 * b * R) :
    |inner ℝ x y - R ^ 2 * inner ℝ u v| ≤ 9 * b * R ^ 2 := by
  have h1 := (abs_real_inner_le_norm (x - R • u) y).trans
    (mul_le_mul hx' hy (norm_nonneg _) ((norm_nonneg _).trans hx'))
  have h2 := (abs_real_inner_le_norm (R • u) (y - R • v)).trans
    (mul_le_mul_of_nonneg_left hy' (norm_nonneg _))
  rw [inner_sub_left, real_inner_smul_left] at h1
  rw [inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    norm_smul_of_nonneg hR.le, hu, mul_one] at h2
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h1, abs_le.mp h2]


/-- If a balanced half power is rounded to integer rows with mesh s at
most 2ε times the root mean square row length, their normalized assignment
loses at most an explicit power and rounding error.
[OD14, §11.7, (SDP), numerical error made explicit]

**Proof sketch.** Balance puts each row length within 2nε of the common
scale in relative terms. Rounding costs at most the same amount. Normalize
the nonzero integer rows and apply the Gram error estimate, then compare
with the optimal shifted score. -/
theorem ShiftBound.rounded_score [NeZero n] {q : ℕ} (h : ShiftBound G K (q + q) A)
    (hG : IsValid G) (hK : 2 * n + 2 ≤ K) (hp : n * (K + 1) ≤ (q + q : ℕ) + (1 : ℝ))
    {ε s R : ℝ} (hε : 4 * n * ε < 1) (hR : 0 < R)
    (hT : (A ^ (q + q)).trace = n * R ^ 2)
    (hb : ∀ i j, (A ^ (q + q)) i i - (A ^ (q + q)) j j ≤
      2 * ε * (A ^ (q + q)).trace)
    (hs : 0 < s) (hmesh : s ≤ 2 * ε * R) (V : Fin n → Fin n → ℤ)
    (hV : ∀ i j, |(A ^ q) i j - s * V i j| ≤ s) :
    ∃ U : Fin n → EuclideanSpace ℝ (Fin n), IsSDPAssignment U ∧
      (∀ i, ∃ c : ℝ, 0 < c ∧ ∀ j, U i j = c * V i j) ∧
      2 * (sdpOptimum G - sdpValue G U) ≤
        n ^ 2 * (K + 2) / ((q + q : ℕ) + (1 : ℝ)) + (n * K + 1) * (18 * n * ε) := by
  let b := 2 * n * ε
  let X := vectorRow (A ^ q)
  let Y := fun i => WithLp.toLp 2 (fun j => s * (V i j : ℝ))
  let U := fun i => ‖Y i‖⁻¹ • Y i
  have hn := row_norms h.psd.1 hR hT hb
  have hrow (i : Fin n) : 0 < ‖Y i‖ ∧ ‖X i - R • U i‖ ≤ 3 * b * R := by
    apply normalize_row _ _ hR (by linarith) (hn i)
    exact (coord_error _ _ hs.le (hV i)).trans (by
      linarith only [mul_le_mul_of_nonneg_left hmesh (Nat.cast_nonneg n)])
  have hu : IsSDPAssignment U := by
    intro i
    dsimp only [U]
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (hrow i).1.le), inv_mul_cancel₀ (hrow i).1.ne']
  refine ⟨U, hu, fun i => ⟨‖Y i‖⁻¹ * s, mul_pos (inv_pos.mpr (hrow i).1) hs, ?_⟩,
    h.approximation hG hK hp U hu ?_⟩
  · intro j
    simp only [U, Y, PiLp.smul_apply, smul_eq_mul, mul_assoc]
  · intro i j
    have hy : ‖X j‖ ≤ 2 * R := by
      have hj : |‖X j‖ - R| ≤ 2 * n * ε * R := hn j
      nlinarith [abs_le.mp hj, mul_lt_mul_of_pos_right hε hR]
    have he := gram_error _ _ _ _ hR (hu i) hy (hrow i).2 (hrow j).2
    rw [power_gram h.psd.1 i j, hT, mul_assoc (n : ℝ) (R ^ 2), ← mul_sub, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n)]
    exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)).trans_eq (by dsimp [b]; ring)


/-- A balanced power can be rounded using only integer ratios. Let M be
the largest absolute entry in any positive integer scaling of the half
power. Dividing the entries times D by M to within one unit suffices if
D ≥ 1/ε. [OD14, §11.7, (SDP), explicit finite precision]

**Proof sketch.** The largest entry is positive in magnitude because the
power trace is positive. It is at most twice the root mean square row
length in the original scale. This makes its D-th part a sufficiently
fine mesh for the normalized-row estimate. -/
theorem ShiftBound.integer_score [NeZero n] {q : ℕ} (h : ShiftBound G K (q + q) A)
    (hG : IsValid G) (hK : 2 * n + 2 ≤ K) (hp : n * (K + 1) ≤ (q + q : ℕ) + (1 : ℝ))
    {ε : ℝ} (hε : 4 * n * ε < 1)
    (hb : ∀ i j, (A ^ (q + q)) i i - (A ^ (q + q)) j j ≤
      2 * ε * (A ^ (q + q)).trace)
    (D : ℕ) (hD : 1 ≤ D * ε)
    (V : Fin n → Fin n → ℤ)
    {M : ℝ} (hm : ∀ i j, |(A ^ q) i j| ≤ M)
    (hmax : ∃ i j, |(A ^ q) i j| = M)
    (hV : ∀ i j, |D * (A ^ q) i j - M * V i j| ≤ M) :
    ∃ U : Fin n → EuclideanSpace ℝ (Fin n), IsSDPAssignment U ∧
      (∀ i, ∃ c : ℝ, 0 < c ∧ ∀ j, U i j = c * V i j) ∧
      2 * (sdpOptimum G - sdpValue G U) ≤
        n ^ 2 * (K + 2) / ((q + q : ℕ) + (1 : ℝ)) + (n * K + 1) * (18 * n * ε) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hd : (0 : ℝ) < D := lt_of_le_of_ne (Nat.cast_nonneg _) (by
    intro hzero
    rw [← hzero] at hD
    linarith)
  have ht : 0 < (A ^ (q + q)).trace := by
    have hu := trace_pow_succ_le h.psd (h.spectral_bound (by linarith) hp) (q + q)
    exact pos_of_mul_pos_right ((zero_lt_one.trans_le (h.one_le hK hp)).trans_le hu)
      (by linarith)
  let R := Real.sqrt ((A ^ (q + q)).trace / n)
  have hr : 0 < R := Real.sqrt_pos.mpr (div_pos ht hn)
  have hT : (A ^ (q + q)).trace = n * R ^ 2 := by
    rw [show R ^ 2 = _ from Real.sq_sqrt (div_pos ht hn).le, mul_div_cancel₀ _ hn.ne']
  have hM : 0 < M := by
    by_contra! hle
    have hz : A ^ q = 0 := Matrix.ext fun i j =>
      abs_nonpos_iff.mp ((hm i j).trans hle)
    rw [pow_add, hz, zero_mul, trace_zero] at ht
    exact ht.false
  have hmesh : M / D ≤ 2 * ε * R := by
    obtain ⟨i, j, hij⟩ := hmax
    have hu : M ≤ ‖vectorRow (A ^ q) i‖ := by
      rw [← hij, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (vectorRow (A ^ q) i) j
    apply (div_le_iff₀ hd).mpr
    linarith only [hu, (abs_le.mp (row_norms h.psd.1 hr hT hb i)).2,
      mul_le_mul_of_nonneg_right hD hr.le, mul_lt_mul_of_pos_right hε hr, hr]
  refine h.rounded_score hG hK hp hε hr hT hb (div_pos hM hd) hmesh V ?_
  intro i j
  have he : (A ^ q) i j - M / D * V i j = (D * (A ^ q) i j - M * V i j) / D := by
    field_simp
  rw [he, abs_div, abs_of_pos hd]
  exact div_le_div_of_nonneg_right (hV i j) hd.le

end BooleanAnalysis.GaussianSpace.MaxCut
