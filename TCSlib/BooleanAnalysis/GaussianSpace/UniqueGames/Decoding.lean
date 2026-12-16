/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.UniqueGamesDefinitions
import TCSlib.BooleanAnalysis.GaussianSpace.MajorityIsStablest

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Decoding noisy influences in the Unique Games reduction

## Main definitions

We use the permutation tables and assignment value of `UniqueGamesDefinitions`.
Constraint indices distinguish repeated constraints.

## Main results

Bound the total noisy influence independently of the alphabet size and turn
correlated left and right labels into an assignment to the original game.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014, §7.3, Exercises 7.27 and 7.30(h), §11.7, Theorem 11.74.
* [KKMO07] S. Khot, G. Kindler, E. Mossel and R. O'Donnell, Optimal inapproximability
  results for MAX-CUT and other 2-variable CSPs?, SIAM Journal on Computing 37
  (2007), 319–357.
-/

namespace BooleanAnalysis.GaussianSpace.UniqueGames

open ThresholdFunctions

/-- Each degree multiplier, scaled by the noise rate, is bounded by one.
Compare each term with the smallest term of the finite geometric sum. -/
private lemma degree_bound {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (d : ℕ) :
    (d : ℝ) * ρ ^ (d - 1) ≤ 1 / (1 - ρ) := by
  calc
    _ = ∑ _ ∈ Finset.range d, ρ ^ (d - 1) := by simp
    _ ≤ ∑ k ∈ Finset.range d, ρ ^ k := by
      apply Finset.sum_le_sum
      intro k hk
      exact pow_le_pow_of_le_one hρ.1 hρ.2.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))
    _ ≤ _ := by
      rw [le_div_iff₀ (sub_pos.mpr hρ.2), geom_sum_mul_neg]
      exact sub_le_self _ (pow_nonneg hρ.1 _)

/-- The noisy influences of a bounded test have total mass at most the
reciprocal noise rate. [OD14, §7.3, Ex. 7.30(h)]

**Proof sketch.** Group influences by Fourier set. Bound the multiplier of
each squared coefficient by the geometric sum, then use Parseval. -/
lemma sum_noisyInfluence_le {q : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (f : BooleanFunc q) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j, KKL.noisyInfluence ρ j f ≤ 1 / (1 - ρ) := by
  rw [KKL.sum_noisyInfluence]
  calc
    _ ≤ ∑ S : Finset (Fin q), 1 / (1 - ρ) * fourierCoeff f S ^ 2 :=
      Finset.sum_le_sum fun S _ =>
        mul_le_mul_of_nonneg_right (degree_bound hρ _) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← parseval, innerProduct_eq]
      apply mul_le_of_le_one_right (by exact div_nonneg zero_le_one (sub_nonneg.mpr hρ.2.le))
      rw [← expect_const (n := q) 1]
      exact expect_mono fun x => mul_le_one₀ (hf x).2 (hf x).1 (hf x).2

/-- A sum of indicators over constraint positions retains multiplicities. -/
lemma sum_flags {α : Type} (xs : List α) (p : α → Bool) :
    (∑ i : Fin xs.length, if p (xs.get i) then (1 : ℝ) else 0) =
      (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_cons_zero]
    by_cases h : p x = true <;> simp at ih <;> simp [h, ih, add_comm]

/-- A strategy cannot satisfy more than the optimum fraction of constraints.
[OD14, §7.3] The sum counts each constraint at its own position. -/
lemma satisfied_le_optimum {q : ℕ} (G : List UniqueGameConstraint) (label : ℕ → Fin q) :
    (∑ i : Fin G.length, if (G.get i).table[(label (G.get i).right).val]? =
      some (label (G.get i).left).val then (1 : ℝ) else 0) ≤
      G.length * uniqueGameOptimum q G := by
  have hb : BddAbove (Set.range (uniqueGameAssignmentValue (q := q) G)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨a, rfl⟩
    rw [uniqueGameAssignmentValue.eq_def]
    exact div_le_one_of_le₀ (by exact_mod_cast List.length_filter_le _ _) (by positivity)
  have h := le_csSup hb (Set.mem_range_self label)
  rw [uniqueGameAssignmentValue.eq_def] at h
  rw [uniqueGameOptimum.eq_def, mul_comm]
  by_cases hn : G = []
  · subst G; simp
  have hp : (0 : ℝ) < G.length := by exact_mod_cast List.length_pos_of_ne_nil hn
  apply le_trans _ ((div_le_iff₀ hp).mp h)
  exact le_of_eq (by simpa using sum_flags G (fun e =>
    decide (e.table[(label e.right).val]? = some (label e.left).val)))

/-- Flipping one fair bit preserves the sum over all masks. -/
private lemma flip_sum {V : Type} [Fintype V] [DecidableEq V] (u : V)
    (f : (V → Bool) → ℝ) :
    (∑ m : V → Bool, f (fun x => if x = u then !m x else m x)) = ∑ m, f m := by
  let flip (m : V → Bool) (x : V) := if x = u then !m x else m x
  have h : Function.Involutive flip := by
    intro m
    funext x
    by_cases hx : x = u <;> simp [flip, hx]
  exact Equiv.sum_comp (h.toPerm flip) f

/-- Any prescribed orientation of two distinct fair bits occurs one quarter
of the time. Flip each of the two bits to pair equal-sized classes. -/
private lemma oriented_masks {V : Type} [Fintype V] [DecidableEq V] {u v : V} (h : u ≠ v) :
    4 * (∑ m : V → Bool, if m u = true ∧ m v = false then (1 : ℝ) else 0) =
      Fintype.card (V → Bool) := by
  have hu := flip_sum u (fun m => if m u = true ∧ m v = false then 1 else 0)
  have hv := flip_sum v (fun m => if m v = false then 1 else 0)
  simp only [ite_true, if_neg h.symm, Bool.not_eq_true', Bool.not_eq_false'] at hu hv
  have pair : ∀ a b : Bool, (if a = false ∧ b = false then (1 : ℝ) else 0) +
      (if a = true ∧ b = false then 1 else 0) = if b = false then 1 else 0 := by
    intro a b
    cases a <;> cases b <;> norm_num
  have total : ∀ b : Bool, (if b = true then (1 : ℝ) else 0) +
      (if b = false then 1 else 0) = 1 := by intro b; cases b <;> simp
  have sum₂ := congrArg (fun x => x + ∑ m : V → Bool,
    if m u = true ∧ m v = false then (1 : ℝ) else 0) hu
  have sum₁ := congrArg (fun x => x + ∑ m : V → Bool, if m v = false then (1 : ℝ) else 0) hv
  simp only [← Finset.sum_add_distrib, pair, total, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at sum₂ sum₁
  simp only [Finset.sum_add_distrib] at sum₂ sum₁
  linarith

/-- With separate labels for the two roles of each variable, the value increases
by at most a factor of four. [OD14, §7.3, Ex. 7.27]

**Proof sketch.** Independently select a role at each mentioned vertex. For each
satisfied constraint, the mask chooses both desired roles on one quarter of
all masks, since its endpoints are distinct. Sum over masks and constraints. -/
private lemma two_roles {q : ℕ} (G : List UniqueGameConstraint)
    (hne : ∀ e ∈ G, e.left ≠ e.right) (L R : ℕ → Fin q) :
    (∑ i : Fin G.length, if (G.get i).table[(R (G.get i).right).val]? =
      some (L (G.get i).left).val then (1 : ℝ) else 0) ≤
      4 * (G.length * uniqueGameOptimum q G) := by
  let V := (G.map UniqueGameConstraint.left ++ G.map UniqueGameConstraint.right).toFinset
  let mix (m : V → Bool) (v : ℕ) :=
    if h : v ∈ V then (if m ⟨v, h⟩ then L v else R v) else L v
  let score (e : UniqueGameConstraint) (a b : ℕ → Fin q) : ℝ :=
    if e.table[(b e.right).val]? = some (a e.left).val then 1 else 0
  have edge (e : UniqueGameConstraint) (he : e ∈ G) :
      (Fintype.card (V → Bool) : ℝ) * score e L R ≤
        4 * ∑ m : V → Bool, score e (mix m) (mix m) := by
    let u : V := ⟨e.left, List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_map_of_mem he))⟩
    let v : V := ⟨e.right, List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_map_of_mem he))⟩
    have huv : u ≠ v := fun h => hne e he (congrArg Subtype.val h)
    rw [← oriented_masks huv, mul_assoc, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro m _
    split
    · next hm =>
      simp [score, mix, show e.left ∈ V from u.property, show e.right ∈ V from v.property,
        show m ⟨e.left, u.property⟩ = true from hm.1,
        show m ⟨e.right, v.property⟩ = false from hm.2]
    · simp only [zero_mul]
      unfold score
      split <;> norm_num
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card (V → Bool) by positivity)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => edge (G.get i) (List.get_mem _ _))).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm (Fintype.card _ : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun m _ => satisfied_le_optimum G (mix m))

/-- Choose the best label separately at each vertex. A weighted sum of scores
is at most the resulting deterministic score times the mass bound.

**Proof sketch.** Partition the constraints by their vertex. Within each part
interchange the two finite sums and bound every label's aggregate score by
the maximum for that part. -/
private lemma best_response {I : Type} [Fintype I] {q : ℕ} [NeZero q]
    (v : I → ℕ) (score : I → Fin q → ℝ) (hs : ∀ i j, 0 ≤ score i j)
    (w : ℕ → Fin q → ℝ) (hw : ∀ u j, 0 ≤ w u j) {B : ℝ} (hb : ∀ u, ∑ j, w u j ≤ B) :
    ∃ R : ℕ → Fin q, (∑ i, ∑ j, w (v i) j * score i j) ≤ B * ∑ i, score i (R (v i)) := by
  let fiber (u : ℕ) := Finset.univ.filter fun i => v i = u
  let total (u : ℕ) (j : Fin q) := ∑ i ∈ fiber u, score i j
  choose R _ hR using fun u => Finset.exists_max_image Finset.univ (total u) Finset.univ_nonempty
  refine ⟨R, ?_⟩
  have hv : ∀ i ∈ Finset.univ, v i ∈ Finset.univ.image v :=
    fun _ hi => Finset.mem_image_of_mem _ hi
  rw [← Finset.sum_fiberwise_of_maps_to hv, ← Finset.sum_fiberwise_of_maps_to hv
    (fun i => score i (R (v i))), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, w u j * total u j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show total u j = ∑ i ∈ fiber u, score i j from rfl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    _ ≤ ∑ j, w u j * total u (R u) := Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hR u j hj) (hw u j)
    _ ≤ B * total u (R u) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hb u) (Finset.sum_nonneg fun i _ => hs i _)
    _ = _ := by
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

/-- Weighted votes for right labels that meet a fixed left labeling have total
mass bounded by four times the game value times the per-vertex mass budget,
in units of the constraint count. [OD14, §7.3, Ex. 7.30(h)]

**Proof sketch.** Take the best right label at each vertex and combine the two
roles by a fair mask. This avoids a loss depending on the alphabet size. -/
lemma weighted_votes_le {q : ℕ} [NeZero q] (G : List UniqueGameConstraint)
    (hne : ∀ e ∈ G, e.left ≠ e.right) (L : ℕ → Fin q)
    (w : ℕ → Fin q → ℝ) (hw : ∀ u j, 0 ≤ w u j)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ u, ∑ j, w u j ≤ B) :
    (∑ i : Fin G.length, ∑ j : Fin q, if (G.get i).table[j.val]? =
      some (L (G.get i).left).val then w (G.get i).right j else 0) ≤
      B * (4 * (G.length * uniqueGameOptimum q G)) := by
  let score (i : Fin G.length) (j : Fin q) : ℝ :=
    if (G.get i).table[j.val]? = some (L (G.get i).left).val then 1 else 0
  obtain ⟨R, hr⟩ := best_response (fun i => (G.get i).right) score
    (fun _ _ => by unfold score; split <;> norm_num) w hw hb
  simpa only [score, mul_ite, mul_one, mul_zero] using
    hr.trans (mul_le_mul_of_nonneg_left (two_roles G hne L R) hB)

/-- Constraint positions with a given left endpoint. [OD14, §7.3, Ex. 7.30(h)] -/
def star (G : List UniqueGameConstraint) (u : ℕ) : Finset (Fin G.length) :=
  Finset.univ.filter fun i => (G.get i).left = u

/-- The star at u selects exactly the positions whose left endpoint is u. -/
lemma star_eq (G : List UniqueGameConstraint) (u : ℕ) :
    star G u = Finset.univ.filter fun i => (G.get i).left = u := rfl

/-- The mass that a constraint sends to a left label from its right endpoint.
[OD14, §7.3, Ex. 7.30(h)] -/
noncomputable def vote {q : ℕ} (w : ℕ → Fin q → ℝ) (e : UniqueGameConstraint)
    (a : Fin q) : ℝ :=
  ∑ j : Fin q, if e.table[j.val]? = some a.val then w e.right j else 0

/-- The vote sums the weights of all labels mapped to a by the table. -/
lemma vote_eq {q : ℕ} (w : ℕ → Fin q → ℝ) (e : UniqueGameConstraint) (a : Fin q) :
    vote w e a = ∑ j : Fin q, if e.table[j.val]? = some a.val then w e.right j else 0 := rfl

/-- Excess acceptance can be charged to votes for a single left label at each
vertex. [OD14, §7.3, Ex. 7.30(h)]

**Proof sketch.** At a vertex exceeding the baseline, choose a label with
average vote at least τ. Its votes cover the entire possible excess there.
At all other vertices an arbitrary label suffices. Sum over left stars. -/
private lemma charge_stars {q : ℕ} [NeZero q] (G : List UniqueGameConstraint)
    (s : ℕ → ℝ) (w : ℕ → Fin q → ℝ) (hw : ∀ u j, 0 ≤ w u j)
    {τ b : ℝ} (hτ : 0 < τ) (hb : 0 ≤ b) (hs : ∀ u, s u ≤ 2)
    (h : ∀ u, b < s u → ∃ a, (star G u).card * τ ≤
      ∑ i ∈ star G u, vote w (G.get i) a) :
    ∃ L : ℕ → Fin q, τ * (∑ i : Fin G.length, (s (G.get i).left - b)) ≤
      2 * ∑ i : Fin G.length, vote w (G.get i) (L (G.get i).left) := by
  have local_bound (u : ℕ) : ∃ a, τ * ((star G u).card * (s u - b)) ≤
      2 * ∑ i ∈ star G u, vote w (G.get i) a := by
    by_cases hu : b < s u
    · obtain ⟨a, ha⟩ := h u hu
      refine ⟨a, ?_⟩
      have hle := mul_le_mul_of_nonneg_left (show s u - b ≤ 2 by linarith [hs u])
        (show (0 : ℝ) ≤ (star G u).card * τ by positivity)
      linarith
    · refine ⟨0, le_trans (mul_nonpos_of_nonneg_of_nonpos hτ.le
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (not_lt.mp hu)))) ?_⟩
      apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg
      intro i _
      rw [vote_eq]
      exact Finset.sum_nonneg fun _ _ => ite_nonneg (hw _ _) le_rfl
  choose L hL using local_bound
  refine ⟨L, ?_⟩
  let v (i : Fin G.length) := (G.get i).left
  have hv : ∀ i ∈ Finset.univ, v i ∈ Finset.univ.image v :=
    fun _ hi => Finset.mem_image_of_mem _ hi
  rw [← Finset.sum_fiberwise_of_maps_to hv, ← Finset.sum_fiberwise_of_maps_to hv
    (fun i => vote w (G.get i) (L (v i))), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  have hu (i : Fin G.length) (hi : i ∈ star G u) : (G.get i).left = u :=
    (Finset.mem_filter.mp hi).2
  convert hL u using 2
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi => by rw [hu i hi]
  · exact Finset.sum_congr rfl fun i hi => by rw [show v i = u from hu i hi]

/-- For a game of low value, balanced tests on left stars have low average
agreement whenever noisy influence is bounded by the incoming votes.
[OD14, §7.3, Ex. 7.30(h), §11.7, Thm. 11.74]

**Proof sketch.** If a star beats the no-notables bound, its test has a
notable coordinate. Charge its excess agreement to the noisy influences of
the corresponding right coordinates. Their total per vertex is bounded by
Parseval. Decoding the votes bounds the total charge by the game optimum. -/
lemma agreement_sum_le {q : ℕ} [NeZero q] (G : List UniqueGameConstraint)
    (hne : ∀ e ∈ G, e.left ≠ e.right) {ρ r τ b : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hτ : 0 < τ) (hb : 0 ≤ b)
    (sound : ∀ f : BooleanFunc q, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) → expect f = 1 / 2 →
      (∀ i, KKL.noisyInfluence ρ i f ≤ τ) → 2 * noiseStability r f ≤ b)
    (F H : ℕ → BooleanFunc q) (hf : ∀ u x, F u x ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ u, expect (F u) = 1 / 2) (hh : ∀ v x, H v x ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ u a, (star G u).card * KKL.noisyInfluence ρ a (F u) ≤
      ∑ i ∈ star G u, vote (fun v j => KKL.noisyInfluence ρ j (H v)) (G.get i) a) :
    τ * ((∑ i : Fin G.length, 2 * noiseStability r (F (G.get i).left)) - G.length * b) ≤
      2 * (1 / (1 - ρ) * (4 * (G.length * uniqueGameOptimum q G))) := by
  let w (v : ℕ) (j : Fin q) := KKL.noisyInfluence ρ j (H v)
  have hw (v : ℕ) (j : Fin q) : 0 ≤ w v j := by
    dsimp only [w]
    rw [KKL.noisyInfluence.eq_def]
    exact Finset.sum_nonneg fun _ _ =>
      ite_nonneg (mul_nonneg (pow_nonneg hρ.1 _) (sq_nonneg _)) le_rfl
  have hs (u : ℕ) : 2 * noiseStability r (F u) ≤ 2 :=
    mul_le_of_le_one_right (by norm_num)
      (MajorityIsStablest.noiseStability_le_one _ (hf u) hr)
  have notable (u : ℕ) (hu : b < 2 * noiseStability r (F u)) :
      ∃ a, (star G u).card * τ ≤ ∑ i ∈ star G u, vote w (G.get i) a := by
    obtain ⟨a, ha⟩ := not_forall.mp (mt (sound _ (hf u) (hm u)) hu.not_ge)
    exact ⟨a, (mul_le_mul_of_nonneg_left (not_le.mp ha).le (by positivity)).trans (hv u a)⟩
  obtain ⟨L, hL⟩ := charge_stars G _ w hw hτ hb hs notable
  have hB := weighted_votes_le G hne L w hw (div_nonneg zero_le_one (sub_nonneg.mpr hρ.2.le))
    (fun v => sum_noisyInfluence_le hρ _ (hh v))
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] using hL.trans (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 2))

end BooleanAnalysis.GaussianSpace.UniqueGames
