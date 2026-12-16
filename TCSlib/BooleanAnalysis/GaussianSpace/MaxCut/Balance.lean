/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.PowerBound
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCutDefinitions
import Mathlib.LinearAlgebra.Matrix.Gershgorin

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Balancing powers by transfers between diagonal entries

## Main definitions

The diagonal is variable and all off-diagonal entries are the negatives of
the normalized edge weights.

## Main results

A trace-power bound keeps every iterate positive semidefinite. Repeated
transfers from high to low diagonal entries of the power yield near equality
of the squared row norms of the half power.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University
  Press, 2014, §11.7, numerical tolerance preceding (11.34). The balancing
  procedure supplies details of the optimization omitted in the text.
-/

namespace BooleanAnalysis.GaussianSpace.MaxCut

open Matrix Hypercontractivity

variable {n : ℕ} {G : WeightedDigraph (Fin n)} {A : Matrix (Fin n) (Fin n) ℝ}

/-- A balanced-shift iterate has fixed off-diagonal entries and mean
diagonal K. It is positive semidefinite and its potential is at most
the initial spectral upper bound. -/
structure ShiftBound (G : WeightedDigraph (Fin n)) (K : ℝ) (p : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Prop where
  off : ∀ i j, i ≠ j → A i j = -G.edgeWeight i j
  mean : A.trace = n * K
  psd : A.PosSemidef
  cap : (A ^ (p + 1)).trace ≤ n * (K + 1) ^ (p + 1)

variable {K : ℝ} {p : ℕ}

/-- The diagonal shift of a graph is symmetric and its eigenvalues lie
within one of a diagonal entry.
**Proof sketch.** Use symmetry off the diagonal and Gershgorin's theorem.
The total edge weight bounds each deleted row sum. -/
private lemma shift_spectrum (hG : IsValid G)
    (ho : ∀ i j, i ≠ j → A i j = -G.edgeWeight i j) :
    ∃ h : A.IsHermitian, ∀ i, ∃ j, |h.eigenvalues i - A j j| ≤ 1 := by
  have h : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    by_cases hij : i = j
    · rw [hij]
    · rw [ho i j hij, ho j i (Ne.symm hij), hG.2.1]
  refine ⟨h, fun i => ?_⟩
  obtain ⟨j, hj⟩ := eigenvalue_mem_ball (A := A) (μ := h.eigenvalues i)
    (by rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum_toLin']
        exact h.eigenvalues_mem_spectrum_real i)
  rw [Metric.mem_closedBall, Real.dist_eq] at hj
  refine ⟨j, hj.trans ?_⟩
  calc
    _ = ∑ l ∈ Finset.univ.erase j, G.edgeWeight j l := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [ho j l (Finset.mem_erase.mp hl).1.symm, norm_neg, Real.norm_eq_abs,
        abs_of_nonneg (hG.1 _ _)]
    _ ≤ ∑ l, G.edgeWeight j l := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) (fun l _ _ => hG.1 _ _)
    _ ≤ 1 := by
      rw [← hG.2.2.1]
      exact Finset.single_le_sum (f := fun i => ∑ l, G.edgeWeight i l)
        (fun i _ => Finset.sum_nonneg fun l _ => hG.1 _ _) (Finset.mem_univ j)

/-- A constant shift of at least one is a valid initial iterate.
**Proof sketch.** Gershgorin bounds the spectrum between K−1 and K+1.
Sum the corresponding power bounds over the eigenvalues. -/
theorem initial_shift_bound (hG : IsValid G) (hK : 1 ≤ K)
    (ho : ∀ i j, i ≠ j → A i j = -G.edgeWeight i j) (hd : ∀ i, A i i = K) :
    ShiftBound G K p A := by
  obtain ⟨h, hs⟩ := shift_spectrum hG ho
  have hb (i) : |h.eigenvalues i - K| ≤ 1 := by
    obtain ⟨j, hj⟩ := hs i
    rwa [hd] at hj
  refine ⟨ho, ?_, h.posSemidef_iff_eigenvalues_nonneg.mpr ?_, ?_⟩
  · change ∑ i, A i i = _
    simp [hd]
  · intro i
    change 0 ≤ h.eigenvalues i
    linarith [(abs_le.mp (hb i)).1]
  · rw [trace_pow_spectral h]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      pow_le_pow_left₀ (show 0 ≤ h.eigenvalues i by linarith [abs_le.mp (hb i)])
        (show h.eigenvalues i ≤ K + 1 by linarith [abs_le.mp (hb i)]) (p + 1))

/-- For a sufficiently high power the trace cap allows only one unit of
slack above the initial spectral bound.
**Proof sketch.** Bernoulli's inequality absorbs the dimension factor. -/
lemma ShiftBound.spectral_bound (h : ShiftBound G K p A) (hK : 1 ≤ K)
    (hp : n * (K + 1) ≤ p + 1) (i : Fin n) : h.psd.1.eigenvalues i ≤ K + 2 := by
  have hpos : 0 < K + 1 := by linarith
  have hn : (n : ℝ) ≤ (1 + (K + 1)⁻¹) ^ (p + 1) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith [inv_pos.mpr hpos] : -2 ≤ (K + 1)⁻¹) _)
    push_cast
    rw [← div_eq_mul_inv]
    linarith [(le_div_iff₀ hpos).mpr hp]
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero p) (by linarith : 0 ≤ K + 2)
  refine (eigenvalue_pow_le_trace h.psd i _).trans (h.cap.trans ?_)
  refine (mul_le_mul_of_nonneg_right hn (pow_nonneg hpos.le _)).trans_eq ?_
  rw [← mul_pow, add_mul, inv_mul_cancel₀ hpos.ne', one_mul]
  congr 1
  ring


/-- Every diagonal stays at least two when K is at least 2n+2.
**Proof sketch.** The deficit of one entry below K+2 is bounded by
the sum of all deficits, which is exactly 2n. -/
lemma ShiftBound.diagonal_bounds (h : ShiftBound G K p A) (hK : 2 * n + 2 ≤ K)
    (hp : n * (K + 1) ≤ p + 1) (i : Fin n) : 2 ≤ A i i ∧ A i i ≤ K + 2 := by
  have hu (j) : A j j ≤ K + 2 := by
    have ht := abs_pow_entry_le h.psd (h.spectral_bound (by linarith) hp) 1 j j
    rw [pow_one, pow_one] at ht
    exact (le_abs_self _).trans ht
  have hs := Finset.single_le_sum (f := fun j => K + 2 - A j j)
    (fun j _ => sub_nonneg.mpr (hu j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, show ∑ j, A j j = _ from h.mean] at hs
  exact ⟨by linarith, hu i⟩

/-- The potential of a nonempty iterate is at least one.
**Proof sketch.** A diagonal of at least two forces an eigenvalue above
one. Its power is a summand of the trace. -/
lemma ShiftBound.one_le [NeZero n] (h : ShiftBound G K p A)
    (hK : 2 * n + 2 ≤ K) (hp : n * (K + 1) ≤ p + 1) :
    1 ≤ (A ^ (p + 1)).trace := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ h.psd.1.eigenvalues
    Finset.univ_nonempty
  have hu := abs_pow_entry_le h.psd (fun i => hj i (Finset.mem_univ _)) 1 0 0
  rw [pow_one, pow_one] at hu
  have hl := (h.diagonal_bounds hK hp 0).1.trans ((le_abs_self _).trans hu)
  exact (one_le_pow₀ (by linarith : 1 ≤ h.psd.1.eigenvalues j)).trans
    (eigenvalue_pow_le_trace h.psd j _)

/-- A transfer along a large diagonal gap preserves the bounds and
contracts the potential.
**Proof sketch.** The donor retains at least one unit of diagonal mass,
which ensures positivity by Gershgorin. The mean is unchanged and the
trace-power descent lemma applies with the common spectral bound. -/
theorem ShiftBound.transfer (h : ShiftBound G K p A) (hG : IsValid G)
    (hK : 2 * n + 2 ≤ K) (hp : n * (K + 1) ≤ p + 1)
    {d ε : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hstep : 8 * p * d ≤ ε) (u v : Fin n)
    (hgap : 2 * ε * (A ^ p).trace ≤ (A ^ p) v v - (A ^ p) u u) :
    let B := A + single u u d - single v v d
    ShiftBound G K p B ∧
      (B ^ (p + 1)).trace ≤ (1 - d * ε / (K + 2)) * (A ^ (p + 1)).trace := by
  intro B
  have hdec := transfer_decreases h.psd (h.spectral_bound (by linarith) hp)
    (by linarith) ⟨u, by linarith [(h.diagonal_bounds hK hp u).1]⟩ hd.1 hε.1 hε.2 u v p hstep hgap
  have hoff : ∀ i j, i ≠ j → B i j = -G.edgeWeight i j := by
    intro i j hij
    dsimp only [B]
    rw [sub_apply, add_apply, single_apply_of_ne _ _ _ _ _ (by grind),
      single_apply_of_ne _ _ _ _ _ (by grind), sub_zero, add_zero, h.off i j hij]
  refine ⟨⟨hoff, ?_, ?_, hdec.trans (le_trans ?_ h.cap)⟩, hdec⟩
  · simp only [B, trace_sub, trace_add, trace_single_eq_same, add_sub_cancel_right, h.mean]
  · obtain ⟨hb, hs⟩ := shift_spectrum hG hoff
    apply hb.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    change 0 ≤ hb.eigenvalues i
    obtain ⟨j, hj⟩ := hs i
    have ht (l : Fin n) : (single l l d : Matrix (Fin n) (Fin n) ℝ) j j ∈ Set.Icc 0 1 := by
      by_cases hl : l = j
      · rw [hl, single_apply_same]; exact hd
      · rw [single_apply_of_ne _ _ _ _ _ (by grind)]; exact ⟨le_rfl, zero_le_one⟩
    have hdj : 1 ≤ B j j := by
      dsimp only [B]
      rw [sub_apply, add_apply]
      linarith [(ht u).1, (ht v).2, (h.diagonal_bounds hK hp j).1]
    linarith [abs_le.mp hj]
  · exact mul_le_of_le_one_left (h.psd.pow _).trace_nonneg
      (sub_le_self _ (div_nonneg (mul_nonneg hd.1 hε.1) (by linarith)))


/-- A polynomial number of multiplicative decreases would force the
potential below one.
**Proof sketch.** Group the steps in batches of J. Bernoulli's inequality
gives a factor of at least two per batch in the reciprocal potential,
and the initial potential is at most n(K+1)^(p+1). -/
private lemma batches_suffice {r : ℝ} (hr : 0 ≤ r) (K J : ℕ) (hJ : 1 ≤ J * r) :
    (n : ℝ) * (K + 1 : ℝ) ^ (p + 1) <
      (1 + r) ^ (J * (n + K * (p + 1))) := by
  have htwo : (2 : ℝ) ≤ (1 + r) ^ J := by
    linarith [one_add_mul_le_pow (by linarith : -2 ≤ r) J]
  have hb (m : ℕ) : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
    simpa only [one_add_one_eq_two, mul_one, add_comm (1 : ℝ)] using (one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) m)
  rw [pow_mul]
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by norm_num) htwo _)
  rw [pow_add (2 : ℝ), pow_mul]
  exact (mul_lt_mul_of_pos_right (show (n : ℝ) < 2 ^ n by linarith [hb n])
    (by positivity : 0 < (K + 1 : ℝ) ^ (p + 1))).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hb K) _) (by positivity))

/-- A fixed number of balancing steps gives a nearly constant diagonal
of the power, provided each nonterminal step makes an admissible transfer.

**Proof sketch.** A terminal state is fixed. If the final state is not
terminal then every previous step contracted the trace. Multiply the final
potential by the accumulated growth factor and compare the lower and
upper bounds, contradicting the batch estimate. -/
theorem balance_after_steps [NeZero n] (hG : IsValid G) {K J : ℕ}
    (hK : 2 * (n : ℝ) + 2 ≤ K) (hp : n * (K + 1 : ℝ) ≤ p + 1)
    {d ε : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hstep : 8 * p * d ≤ ε) (hJ : 1 ≤ J * (d * ε / (K + 2 : ℝ)))
    (X : ℕ → Matrix (Fin n) (Fin n) ℝ) (hinit : ShiftBound G K p (X 0))
    (hnext : ∀ t, (X (t + 1) = X t ∧ ∀ u v,
        ((X t) ^ p) v v - ((X t) ^ p) u u ≤ 2 * ε * ((X t) ^ p).trace) ∨
      ∃ u v, 2 * ε * ((X t) ^ p).trace < ((X t) ^ p) v v - ((X t) ^ p) u u ∧
        X (t + 1) = X t + single u u d - single v v d) :
    let T := J * (n + K * (p + 1))
    ShiftBound G K p (X T) ∧ ∀ u v,
      ((X T) ^ p) v v - ((X T) ^ p) u u ≤ 2 * ε * ((X T) ^ p).trace := by
  let r := d * ε / (K + 2 : ℝ)
  have hr : 0 ≤ r := div_nonneg (mul_nonneg hd.1 hε.1) (by positivity)
  let good (t : ℕ) := ∀ u v,
    ((X t) ^ p) v v - ((X t) ^ p) u u ≤ 2 * ε * ((X t) ^ p).trace
  have hall (t : ℕ) : ShiftBound G K p (X t) := by
    induction t with
    | zero => exact hinit
    | succ t ih =>
      rcases hnext t with ⟨he, _⟩ | ⟨u, v, hg, he⟩
      · rwa [he]
      · rw [he]
        exact (ih.transfer hG hK hp hd hε hstep u v hg.le).1
  intro T
  refine ⟨hall T, ?_⟩
  by_contra hbad
  have hdec (t : ℕ) (ht : ¬ good t) :
      (1 + r) ^ t * ((X t) ^ (p + 1)).trace ≤ ((X 0) ^ (p + 1)).trace := by
    induction t with
    | zero => simp
    | succ t ih =>
      rcases hnext t with ⟨he, hg⟩ | ⟨u, v, hg, he⟩
      · exact (ht (by unfold good; rw [he]; exact hg)).elim
      · have ha := ((hall t).transfer hG hK hp hd hε hstep u v hg.le).2
        rw [← he] at ha
        have hprev : ¬ good t := by
          intro hg'
          exact hg.not_ge (hg' u v)
        rw [pow_succ, mul_assoc]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (ih hprev)
        have hn := ((hall t).psd.pow (p + 1)).trace_nonneg
        change _ ≤ (1 - r) * _ at ha
        nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 + r by positivity),
          mul_nonneg (sq_nonneg r) hn]
  have hlow := (hall T).one_le hK hp
  exact (batches_suffice (n := n) (p := p) hr K J hJ).not_ge
    ((le_mul_of_one_le_right (by positivity) hlow).trans ((hdec T hbad).trans hinit.cap))

end BooleanAnalysis.GaussianSpace.MaxCut
