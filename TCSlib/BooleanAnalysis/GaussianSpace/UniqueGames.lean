/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TCSlib.BooleanAnalysis.GaussianSpace.UniqueGamesDefinitions
import TCSlib.BooleanAnalysis.GaussianSpace.UniqueGames.Emit

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Unique-Games hardness of Max-Cut

## Contents

* `Decoding` bounds weighted label votes by the optimum of the original game.
* `Stars` transports noisy influence through permutation tables and averaging.
* `Ideal` relates dictator cuts and arbitrary cuts to noise stability.
* `Queries` controls the probability that both queries name the same vertex.
* `Rounding` bounds the error in integer edge multiplicities.
* `Edges` converts the multiplicities into a loop-free graph.
* `Scan` reads valid constraints with polynomial-time transducers.
* `Emit` computes the binary Max-Cut instance by nested scans.

## Main definitions

Concrete encodings, objectives, promise reductions and the Unique Games
Conjecture are in `UniqueGamesDefinitions`.

## Main results

The codec and graph adapters connect the finite test to the existing notion of NP-hardness.
The reduction emits a loop-free edge list using a fixed integer frequency table.
The conjecture is a hypothesis of the hardness results.
Note that the proof of the conjecture is not formalized in these files.

## References

* [AB09] S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, §2.2.
* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §7.3, Theorem 7.40, Exercises 7.27, 7.30(h), 7.31,
  §11.7, Theorem 11.74 and Exercise 11.36.
* [KKMO07] S. Khot, G. Kindler, E. Mossel and R. O'Donnell, Optimal inapproximability
  results for MAX-CUT and other 2-variable CSPs?, SIAM Journal on Computing 37
  (2007), 319–357 (conference version 2004).
-/

open scoped BigOperators

namespace BooleanAnalysis.GaussianSpace.UniqueGames

/-- Natural-number rows round-trip through the existing binary CNF codec.
This is a representation adapter for [OD14, §11.7]'s finite CSP inputs.
**Proof sketch.** Apply the existing CNF round-trip theorem and remove the
constant true polarities from each decoded row. -/
theorem parseNatRows_encodeNatRows (rows : List (List ℕ)) :
    parseNatRows (encodeNatRows rows) = some rows := by
  rw [encodeNatRows.eq_def, parseNatRows.eq_def, Std.Sat.CNF.parse_serialize]
  simp [List.map_map, Function.comp_def, List.all_eq_true]

/-- Inverting each encoded entry recovers the whole list. -/
private lemma decode_rows {α : Type} (enc : α → List ℕ) (dec : List ℕ → Option α)
    (xs : List α) (h : ∀ x ∈ xs, dec (enc x) = some x) :
    (xs.map enc).mapM dec = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    simp [h.1, ih h.2]

/-- A valid Unique Games constraint list round-trips through its encoding.
[OD14, §7.3, Unique Games]
**Proof sketch.** Use the row round trip and validate each permutation table. -/
theorem parseUniqueGame_encodeUniqueGame (q : ℕ) (G : List UniqueGameConstraint)
    (hG : ∀ e ∈ G, e.Valid q) :
    parseUniqueGame q (encodeUniqueGame G) = some G := by
  rw [encodeUniqueGame.eq_def, parseUniqueGame.eq_def, parseNatRows_encodeNatRows]
  apply decode_rows
  intro e he
  simp [parseUniqueGameConstraint.eq_1, hG e he]

/-- A loop-free edge list round-trips through the Max-Cut encoding.
[OD14, §11.7, Max-Cut]
**Proof sketch.** Use the row round trip and the endpoint inequality of each edge. -/
theorem parseMaxCut_encodeMaxCut (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 ≠ e.2) : parseMaxCut (encodeMaxCut E) = some E := by
  rw [encodeMaxCut.eq_def, parseMaxCut.eq_def, parseNatRows_encodeNatRows]
  apply decode_rows
  intro e he
  simp [parseMaxCutEdge.eq_1, hE e he]

/-- Each endpoint contributes its successor to the CNF maximum. -/
private lemma endpoints_lt {E : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ E) :
    e.1 < maxCutVertexBound E ∧ e.2 < maxCutVertexBound E := by
  rw [maxCutVertexBound.eq_def, Std.Sat.CNF.numVars.eq_def]
  have bound {k : ℕ} {xs : List ℕ} (hk : k ∈ xs) : k ≤ xs.foldr max 0 :=
    List.le_maximum_of_mem hk (List.foldr_max_of_ne_nil (List.ne_nil_of_mem hk)).symm
  constructor <;> apply Nat.lt_of_succ_le <;> apply bound <;>
    exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem he, by simp⟩

/-- Summing multiplicities selected by a predicate counts the selected list entries.

**Proof sketch.** Induct with a fixed vertex bound. The head increments just one
matrix entry, so the new term contributes exactly the filter's increment. -/
private lemma sum_counts {n : ℕ} (p : ℕ → ℕ → Bool) (E : List (ℕ × ℕ))
    (h : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    (∑ i : Fin n, ∑ j : Fin n,
      if p i j then (E.count (i.val, j.val) : ℝ) else 0) =
      (E.filter fun e => p e.1 e.2).length := by
  induction E with
  | nil => simp
  | cons e E ih =>
    obtain ⟨⟨ha, hb⟩, ht⟩ := List.forall_mem_cons.mp h
    have entry (i j : Fin n) :
        ((e :: E).count (i.val, j.val) : ℝ) = E.count (i.val, j.val) +
          if (⟨e.1, ha⟩ : Fin n) = i then
            (if (⟨e.2, hb⟩ : Fin n) = j then 1 else 0) else 0 := by
      simp [List.count_cons, Prod.ext_iff, Fin.ext_iff, ite_and]
    simp only [entry, ite_add_zero, Finset.sum_add_distrib, ih ht]
    have swap (b : Bool) (c : Prop) [Decidable c] (x : ℝ) :
        (if b then (if c then x else 0) else 0) =
          if c then (if b then x else 0) else 0 := by cases b <;> simp
    by_cases hp : p e.1 e.2 <;> simp [swap, hp]

/-- A symmetric test on the weighted graph accepts the same fraction of edges
as on the input list. [OD14, §11.7]

**Proof sketch.** Move the denominator outside both sums. Exchanging the two
indices identifies the reverse contribution with the forward one. Cancel two,
which also works when the denominator vanishes. -/
private lemma test_weight (E : List (ℕ × ℕ)) (p : ℕ → ℕ → Bool)
    (hp : ∀ u v, p u v = p v u) :
    (∑ i, ∑ j, if p i.val j.val then (maxCutGraph E).edgeWeight i j else 0) =
      ((E.filter fun e => p e.1 e.2).length : ℝ) / (E.length : ℝ) := by
  let n := maxCutVertexBound E
  have rev :
      (∑ i : Fin n, ∑ j : Fin n, if p i j then (E.count (j.val, i.val) : ℝ) else 0) =
        (E.filter fun e => p e.1 e.2).length := by
    rw [Finset.sum_comm, ← sum_counts (n := n) p E (fun _ he => endpoints_lt he)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hp j i]
  have select (b : Bool) (x y : ℝ) :
      (if b then x / y else 0) = (if b then x else 0) / y := by cases b <;> simp
  simp only [maxCutGraph.eq_def, Nat.cast_add, select, ← Finset.sum_div,
    ite_add_zero, Finset.sum_add_distrib]
  rw [rev, sum_counts p E (fun _ he => endpoints_lt he), ← two_mul,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Every nonempty loop-free edge list gives a valid normalized weighted graph.
[OD14, §11.7, random-edge convention]
**Proof sketch.** Endpoint bounds come from the existing CNF variable-count
formula. Symmetrized counts are nonnegative, have zero diagonal and sum to one. -/
theorem maxCutGraph_valid (E : List (ℕ × ℕ)) (hne : E ≠ [])
    (hE : ∀ e ∈ E, e.1 ≠ e.2) : MaxCut.IsValid (maxCutGraph E) := by
  rw [MaxCut.IsValid.eq_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v w
    rw [maxCutGraph.eq_def]
    dsimp
    positivity
  · intro v w
    simp only [maxCutGraph.eq_def, add_comm]
  · simpa [div_self (show (E.length : ℝ) ≠ 0 by simp [hne])]
      using test_weight E (fun _ _ => true) (fun _ _ => rfl)
  · intro v
    have hv : (v.val, v.val) ∉ E := fun he => hE _ he rfl
    simp [maxCutGraph.eq_def, List.count_eq_zero_of_not_mem hv]

/-- The graph adapter's cut value equals the original satisfied edge fraction.
[OD14, §11.7, Max-Cut objective]
**Proof sketch.** Count both orientations of each original edge in the weighted
sum. Symmetric cut indicators cancel the factor of two in the denominator. -/
theorem maxCutGraph_cutValue (E : List (ℕ × ℕ))
    (F : Fin (maxCutVertexBound E) → Bool) (f : ℕ → Bool)
    (hF : ∀ v, F v = f v.val) :
    MaxCut.cutValue (maxCutGraph E) F =
      ((E.filter fun e => f e.1 ≠ f e.2).length : ℝ) / (E.length : ℝ) := by
  rw [MaxCut.cutValue.eq_def]
  simpa [hF] using test_weight E (fun u v => decide (f u ≠ f v))
    (fun u v => by simp [ne_comm])

/-- Promise NP-hardness implies the existing language NP-hardness for every
language that separates the two promises. [OD14, §7.3; AB09, §2.2]

**Proof sketch.** For each NP language, use its promise reduction. Membership
and nonmembership land on opposite sides of the separating language, giving
the existing many-one reducibility contract. -/
theorem PromiseNPHard.separating_language {Y N L : Language Bool}
    (h : PromiseNPHard Y N) (hY : ∀ x, x ∈ Y → x ∈ L) (hN : Disjoint N L) :
    Complexity.NPHard L := by
  rw [Complexity.NPHard_iff]
  intro A hA
  obtain ⟨f, hf, yes, no⟩ := h.2 A hA
  refine (Complexity.polyTimeReducible_iff A L).2 ⟨f, hf, fun x => ⟨fun hx => hY _ (yes x hx), ?_⟩⟩
  intro hx
  by_contra hn
  exact Set.disjoint_left.mp (show Disjoint (α := Set (List Bool)) N L from hN) (no x hn) hx

/-- A parsed graph cannot have optimum both at least β and strictly below α
when α ≤ β. [OD14, §11.7] -/
private lemma maxCut_disjoint {α β : ℝ} (h : α ≤ β) :
    Disjoint (maxCutYes β) (maxCutNo α) := by
  change Disjoint (α := Set (List Bool)) (maxCutYes β) (maxCutNo α)
  apply Set.disjoint_left.mpr
  rintro x ⟨E, he, _, hy⟩ ⟨F, hf, _, hn⟩
  obtain rfl := Option.some.inj (he.symm.trans hf)
  exact hn.not_ge (h.trans hy)

/-- Compose UGC with a family of reductions whose target promises imply the
desired Max-Cut promises. [AB09, Thm. 2.8.1; OD14, §11.7]

**Proof sketch.** Choose the alphabet from UGC at the reduction's tolerance.
Compose the two machines and weaken both optimum bounds. -/
private lemma transfer_hardness {α β a b : ℝ} (hUGC : UniqueGamesConjecture)
    (hgap : α ≤ β) (ha : a ≤ α) (hb : β ≤ b)
    (red : ∃ ε : ℝ, ε ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ ∀ q : ℕ, 0 < q →
      PolyTimePromiseReducible (uniqueGameYes q (1 - ε)) (uniqueGameNo q ε)
        (maxCutYes b) (maxCutNo a)) :
    PromiseNPHard (maxCutYes β) (maxCutNo α) := by
  obtain ⟨ε, hε, reduce⟩ := red
  obtain ⟨q, hq, hard⟩ := hUGC ε hε
  obtain ⟨g, hg, gy, gn⟩ := reduce q hq
  refine ⟨maxCut_disjoint hgap, ?_⟩
  intro A hA
  obtain ⟨f, hf, fy, fn⟩ := hard.2 A hA
  refine ⟨g ∘ f, hg.comp hf, ?_, ?_⟩
  · intro x hx
    obtain ⟨E, he, hn, ho⟩ := gy _ (fy x hx)
    exact ⟨E, he, hn, hb.trans ho⟩
  · intro x hx
    obtain ⟨E, he, hn, ho⟩ := gn _ (fn x hx)
    exact ⟨E, he, hn, ho.trans_le ha⟩

/-- A slightly larger angle leaves room for a positive error on both sides
of the test. [OD14, Ex. 11.36]

**Proof sketch.** Increase the angle by less than πδ. Strict decrease of cosine
gives completeness slack, and the bound on the increase gives soundness slack.
Choose a common error below both. -/
private lemma angle_slack {θ δ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 2) Real.pi)
    (hδ : 0 < δ) :
    ∃ φ ∈ Set.Ioo (Real.pi / 2) Real.pi, ∃ η : ℝ, 0 < η ∧
      φ / Real.pi + η ≤ θ / Real.pi + δ ∧
      (1 - Real.cos θ) / 2 ≤ (1 - Real.cos φ) / 2 - η := by
  obtain ⟨φ, hl, hu⟩ := exists_between
    (lt_min hθ.2 (lt_add_of_pos_right θ (mul_pos hδ Real.pi_pos)))
  obtain ⟨hu, hd⟩ := lt_min_iff.mp hu
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.pi_div_two_pos.le.trans hθ.1.le) hu.le hl
  have hs : φ / Real.pi < θ / Real.pi + δ := by
    field_simp [Real.pi_pos]
    linarith
  obtain ⟨η, hη, he⟩ := exists_between (lt_min (sub_pos.mpr hs)
    (show (0 : ℝ) < (1 - Real.cos φ) / 2 - (1 - Real.cos θ) / 2 by linarith))
  obtain ⟨ha, hb⟩ := lt_min_iff.mp he
  exact ⟨φ, ⟨hθ.1.trans hl, hu⟩, η, hη, by linarith, by linarith⟩

open ThresholdFunctions

/-- The complemented test uses a correlation strictly between zero and one. -/
private lemma test_correlation {φ : ℝ} (hφ : φ ∈ Set.Ioo (Real.pi / 2) Real.pi) :
    -Real.cos φ ∈ Set.Ioo (0 : ℝ) 1 := by
  have h₁ := Real.cos_lt_cos_of_nonneg_of_le_pi Real.pi_div_two_pos.le hφ.2.le hφ.1
  have h₂ := Real.cos_lt_cos_of_nonneg_of_le_pi
    (Real.pi_div_two_pos.le.trans hφ.1.le) le_rfl hφ.2
  rw [Real.cos_pi_div_two] at h₁
  rw [Real.cos_pi] at h₂
  constructor <;> linarith

/-- For balanced acceptance probabilities with no notable coordinate, agreement
on inputs of correlation −cos φ is at most φ/π plus any prescribed loss.
[OD14, §11.7, (11.39) and Thm. 11.74]

**Proof sketch.** Complementing the second query converts the negative-correlation
cut test on an antipodally folded code to a positive-correlation agreement test.
At mean one half the two agreement probabilities coincide. Apply Majority Is
Stablest and Sheppard's formula, choosing the log of the inverse influence
threshold large enough to absorb the error. -/
private lemma agreement_bound {φ η : ℝ} (hφ : φ ∈ Set.Ioo (Real.pi / 2) Real.pi)
    (hη : 0 < η) :
    ∃ τ ρ : ℝ, 0 < τ ∧ ρ ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ {n : ℕ} (f : BooleanFunc n),
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) → expect f = 1 / 2 →
      (∀ i, KKL.noisyInfluence ρ i f ≤ τ) →
      2 * noiseStability (-Real.cos φ) f ≤ φ / Real.pi + η := by
  have hρ := test_correlation hφ
  obtain ⟨C, _, bound⟩ := majority_is_stablest_general_volume
  have ht : Filter.Tendsto (fun t : ℝ => C * Real.log t / ((1 - -Real.cos φ) * t))
      Filter.atTop (nhds 0) := by
    simpa only [pow_one, add_zero, mul_zero, mul_div_assoc] using
      (Real.tendsto_pow_log_div_mul_add_atTop (1 - -Real.cos φ) 0 1
        (by linarith [hρ.2])).const_mul C
  obtain ⟨t, ht₂, herr⟩ := ((Filter.eventually_ge_atTop (2 : ℝ)).and
    (ht.eventually_lt_const (half_pos hη))).exists
  refine ⟨Real.exp (-t), 1 - 1 / Real.log (1 / Real.exp (-t)), Real.exp_pos _, ?_, ?_⟩
  · simp only [one_div, Real.log_inv, Real.log_exp, neg_neg]
    exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)), sub_lt_self _ (by
      exact inv_pos.mpr (by linarith))⟩
  intro n f hf hm hi
  have hs := bound f hf _ (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith)) hi _ hρ
  rw [hm, gaussianHalfspaceStability_half, sheppard_formula ⟨by linarith [hρ.1], hρ.2.le⟩,
    Real.arccos_neg, Real.arccos_cos (Real.pi_div_two_pos.le.trans hφ.1.le) hφ.2.le] at hs
  simp only [one_div, Real.log_inv, Real.log_exp, neg_neg] at hs
  have profile : 2 * (1 / 2 - (Real.pi - φ) / (2 * Real.pi)) = φ / Real.pi := by
    field_simp
    ring
  linarith

/-- Choose the game tolerance independently of the alphabet. For NO games the
ideal agreement score leaves half of the requested loss for implementation
errors. [OD14, §7.3, Ex. 7.30(h), §11.7, Thm. 11.74]

**Proof sketch.** Reserve a quarter of the loss for Majority Is Stablest and
a quarter for the charge from decoding. Choose the game tolerance below the
latter budget divided by the decoding factor, and small enough for completeness. -/
private lemma soundness_parameters {φ η : ℝ} (hφ : φ ∈ Set.Ioo (Real.pi / 2) Real.pi)
    (hη : 0 < η) :
    ∃ ε : ℝ, ε ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ 4 * ε < η ∧
      ∀ {q : ℕ} [NeZero q] (G : List UniqueGameConstraint),
        (∀ e ∈ G, e.Valid q) → uniqueGameOptimum q G < ε →
        ∀ cut : ℕ → BoolCube q → Bool,
          idealScore G (-Real.cos φ) cut ≤ G.length * (φ / Real.pi + η / 2) := by
  obtain ⟨τ, ρ, hτ, hρ, bound⟩ := agreement_bound hφ (show 0 < η / 4 by positivity)
  have hd := sub_pos.mpr hρ.2
  obtain ⟨ε, he, hu⟩ := exists_between (show (0 : ℝ) <
    min (1 / 2) (min (η / 4) (η * τ * (1 - ρ) / 32)) by positivity)
  obtain ⟨he₁, he₂, he₃⟩ := (lt_min_iff.mp hu).imp_right lt_min_iff.mp
  refine ⟨ε, ⟨he, he₁⟩, by linarith, ?_⟩
  intro q _ G hG ho cut
  let H (v : ℕ) := balancedTest (fun x => boolToSign (cut v x))
  have hh (v : ℕ) := balancedTest_mem (cut v)
  have hm (v : ℕ) := balancedTest_expect (fun x => boolToSign (cut v x))
  refine (idealScore_le G (test_correlation hφ).1.le cut).trans ?_
  have hφ₀ := Real.pi_div_two_pos.trans hφ.1
  have hs := agreement_sum_le G (fun e he => (hG e he).1) hρ
    (Set.Ioo_subset_Icc_self (test_correlation hφ))
    hτ (by positivity : 0 ≤ φ / Real.pi + η / 4) bound (starMean G H) H
    (starMean_mem G hh) (starMean_balanced G hm) hh (starMean_votes hG H hρ.1)
  have he₄ := mul_le_mul_of_nonneg_left (ho.trans he₃).le
    (show (0 : ℝ) ≤ G.length by positivity)
  apply le_of_mul_le_mul_left _ hτ
  have err : 2 * (1 / (1 - ρ) * (4 * (G.length * uniqueGameOptimum q G))) ≤
      τ * (G.length * (η / 4)) := by
    field_simp
    linarith
  linarith only [hs, err]

/-- The row parser rejects all negative polarities, so re-encoding its output
recovers the complete input. [AB09, §2.2]

**Proof sketch.** Invert the CNF parser and compare the two lists of clauses.
Each decoded polarity is true, so projecting out the indices and restoring
the polarities preserves every literal. -/
lemma parsed_rows {x : List Bool} {rows : List (List ℕ)}
    (h : parseNatRows x = some rows) : x = encodeNatRows rows := by
  rw [parseNatRows.eq_def] at h
  cases hx : Std.Sat.CNF.parse x with
  | none => simp [hx] at h
  | some φ =>
    rw [Std.Sat.CNF.parse_repr hx, encodeNatRows.eq_def]
    simp [hx, List.all_eq_true] at h
    obtain ⟨hp, rfl⟩ := h
    congr 1
    rw [List.map_map]
    conv_lhs => rw [← List.map_id φ]
    apply List.map_congr_left
    intro row hr
    simp only [Function.comp_apply, List.map_map]
    conv_lhs => rw [← List.map_id row]
    apply List.map_congr_left
    rintro ⟨n, b⟩ hb
    cases b
    · exact (hp row hr n hb).elim
    · rfl

/-- Every parsed game is valid and has a canonical encoding.
[OD14, §7.3, Unique Games]

**Proof sketch.** Invert the row parser, then induct over the rows. Each
successful single-row parse certifies validity and identifies all fields. -/
private lemma parsed_game {q : ℕ} {x : List Bool} {G : List UniqueGameConstraint}
    (h : parseUniqueGame q x = some G) : (∀ e ∈ G, e.Valid q) ∧ x = encodeUniqueGame G := by
  rw [parseUniqueGame.eq_def] at h
  cases hb : parseNatRows x with
  | none => simp [hb] at h
  | some rows =>
    simp [hb] at h
    rw [parsed_rows hb, encodeUniqueGame.eq_def]
    refine (fun h : (∀ e ∈ G, e.Valid q) ∧ rows = G.map (fun e => e.left :: e.right :: e.table) =>
      ⟨h.1, congrArg encodeNatRows h.2⟩) ?_
    clear hb
    induction rows generalizing G with
    | nil =>
      change some [] = some G at h
      simp [← Option.some.inj h]
    | cons row rows ih =>
      rw [List.mapM_cons] at h
      cases hr : parseUniqueGameConstraint q row with
      | none => simp [hr] at h
      | some e =>
        cases ht : rows.mapM (parseUniqueGameConstraint q) with
        | none => simp [hr, ht] at h
        | some es =>
          simp [hr, ht] at h
          subst G
          obtain ⟨hv, rfl⟩ := ih ht
          match row with
          | [] | [_] => simp [parseUniqueGameConstraint.eq_def] at hr
          | u :: v :: table =>
            rw [parseUniqueGameConstraint.eq_1] at hr
            split at hr
            · next he =>
              cases Option.some.inj hr
              exact ⟨List.forall_mem_cons.mpr ⟨he, hv⟩, rfl⟩
            · contradiction

/-- A polynomial-time implementation of the rounded edge list gives the
desired promise reduction. [OD14, §11.7, Ex. 11.36]

**Proof sketch.** Extend a dictator cut from the numbered vertices on YES
inputs. Conversely extend an arbitrary finite graph cut to all natural numbers
on NO inputs. The rounding and collision estimates absorb the two losses. -/
private lemma reduce_of_implementation {q : ℕ} [NeZero q] {φ η ε δ : ℝ}
    (hφ : φ ∈ Set.Ioo (Real.pi / 2) Real.pi) (hη : 0 < η) (hε : 0 < ε)
    (he : 4 * ε < η) (hd : δ ≤ η / 8)
    (sound : ∀ G : List UniqueGameConstraint, (∀ e ∈ G, e.Valid q) →
      uniqueGameOptimum q G < ε → ∀ cut : ℕ → BoolCube q → Bool,
      idealScore G (-Real.cos φ) cut ≤ G.length * (φ / Real.pi + η / 2))
    (collision : ∀ {G : List UniqueGameConstraint}, (∀ e ∈ G, e.Valid q) → G ≠ [] →
      uniqueGameOptimum q G < ε → ((1 + -Real.cos φ) / 2) ^ q ≤ η / 8)
    (k : BoolCube q × BoolCube q → ℕ)
    (approx : ∀ G : List UniqueGameConstraint, G ≠ [] → testEdges k G ≠ [] ∧
      ∀ f : ℕ → Bool,
        let s := idealScore G (-Real.cos φ) (fun v x => f (vertex (q := q) v x)) / G.length
        (((testEdges k G).filter fun e => f e.1 ≠ f e.2).length : ℝ) / (testEdges k G).length ∈
          Set.Icc (s - δ) (s + (((1 + -Real.cos φ) / 2) ^ q + δ)))
    (impl : ∃ g : List Bool → List Bool, Complexity.PolyTimeComputable g ∧
      ∀ G : List UniqueGameConstraint, (∀ e ∈ G, e.Valid q) →
        g (encodeUniqueGame G) = encodeMaxCut (testEdges k G)) :
    PolyTimePromiseReducible (uniqueGameYes q (1 - ε)) (uniqueGameNo q ε)
      (maxCutYes ((1 - Real.cos φ) / 2 - η)) (maxCutNo (φ / Real.pi + η)) := by
  obtain ⟨g, hg, emit⟩ := impl
  have parse (x : List Bool) (G : List UniqueGameConstraint) (hx : parseUniqueGame q x = some G) :
      parseMaxCut (g x) = some (testEdges k G) := by
    obtain ⟨hG, rfl⟩ := parsed_game hx
    rw [emit G hG, parseMaxCut_encodeMaxCut _ (testEdges_loopFree k G)]
  refine ⟨g, hg, ?_, ?_⟩
  · rintro x ⟨G, hx, hn, hy⟩
    refine ⟨_, parse x G hx, (approx G hn).1, ?_⟩
    obtain ⟨cut, hc⟩ := exists_ideal_cut (parsed_game hx).1
      (Set.Ioo_subset_Icc_self (test_correlation hφ)) hε hy
    let f := Function.extend (fun p : ℕ × BoolCube q => vertex p.1 p.2)
      (Function.uncurry cut) (fun _ => false)
    have hf : (fun v x => f (vertex (q := q) v x)) = cut := by
      funext v y
      exact vertex_injective.extend_apply _ _ (v, y)
    have lower := ((approx G hn).2 f).1
    rw [hf] at lower
    rw [MaxCut.optimum.eq_def]
    refine le_trans ?_ (le_csSup (Set.finite_range _).bddAbove
      (Set.mem_range_self (fun v => f v.val)))
    rw [maxCutGraph_cutValue _ _ f (fun _ => rfl)]
    have hl : (0 : ℝ) < G.length := by exact_mod_cast List.length_pos_of_ne_nil hn
    rw [mul_comm] at hc
    linarith only [lower, (le_div_iff₀ hl).mpr hc, he, hd, hη]
  · rintro x ⟨G, hx, hn, ho⟩
    refine ⟨_, parse x G hx, (approx G hn).1, ?_⟩
    rw [MaxCut.optimum.eq_def]
    apply lt_of_le_of_lt (b := φ / Real.pi + 3 * η / 4) _ (by linarith)
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨F, rfl⟩
    let f := Function.extend Fin.val F (fun _ => false)
    rw [maxCutGraph_cutValue _ _ f (fun v => (Fin.val_injective.extend_apply _ _ v).symm)]
    have hc := sound G (parsed_game hx).1 ho (fun v y => f (vertex v y))
    have hl : (0 : ℝ) < G.length := by exact_mod_cast List.length_pos_of_ne_nil hn
    rw [mul_comm] at hc
    exact (((approx G hn).2 f).2).trans (by
      linarith only [(div_le_iff₀ hl).mpr hc, collision (parsed_game hx).1 hn ho, hd])

/-- Assuming the Unique Games Conjecture, approximating Max-Cut beyond the
Goemans–Williamson curve is NP-hard. [OD14, Thm. 11.74; KKMO07]
The source's phrase "UG-hard" is expanded as NP-hardness conditional on UGC.
The reduction uses the project's concrete polynomial-time machine predicate.
The explicit threshold gap specifies the proper nonoverlapping promise regime;
the following separating-language theorem retains all positive source losses.

**Proof sketch.** The negative-correlation noise-sensitivity test has dictator
acceptance `(1-cos θ)/2`; Majority Is Stablest bounds its no-notables acceptance
by `θ/π`. Decode notable coordinates by weighting labels with noisy
influence. Perturb the angle as in Exercise 11.36 to absorb the game and
implementation losses. In a low-value game the alphabet must be large, so
omitting identical queries costs little. Round the kernel and inverse degrees
to integer multiplicities, emit the edges with bounded polynomial-time scans,
and compose the resulting reduction with UGC. -/
theorem maxCut_ug_hard {θ δ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 2) Real.pi) (hδ : 0 < δ)
    (hgap : θ / Real.pi + δ < (1 - Real.cos θ) / 2)
    (hUGC : UniqueGamesConjecture) :
    PromiseNPHard (maxCutYes ((1 - Real.cos θ) / 2))
      (maxCutNo (θ / Real.pi + δ)) := by
  obtain ⟨φ, hφ, η, hη, ha, hb⟩ := angle_slack hθ hδ
  apply transfer_hardness hUGC hgap.le ha hb
  obtain ⟨ε, hε, hεη, sound⟩ := soundness_parameters hφ hη
  have hr := test_correlation hφ
  obtain ⟨ε', he', collision⟩ := collision_tolerance hr (show 0 < η / 8 by positivity)
  refine ⟨min ε ε', ⟨lt_min hε.1 he', (min_le_left _ _).trans_lt hε.2⟩, ?_⟩
  intro q hq
  letI : NeZero q := ⟨hq.ne'⟩
  obtain ⟨δ', hδ', hsmall⟩ := exists_between
    (lt_min (show 0 < η / 8 by positivity) (half_pos (sub_pos.mpr hr.2)))
  obtain ⟨k, hk⟩ := exists_frequency_table q hr hδ' (lt_min_iff.mp hsmall).2
  apply reduce_of_implementation hφ hη (lt_min hε.1 he')
    (by linarith [min_le_left ε ε']) (lt_min_iff.mp hsmall).1.le
    (fun G hG ho => sound G hG (lt_min_iff.mp ho).1)
    (fun hG hn ho => collision hG hn (lt_min_iff.mp ho).2) k hk
  exact emit_testEdges k

/-- For every positive additive loss in the source theorem, any language
separating the Max-Cut completeness and soundness thresholds is NP-hard under
UGC. [OD14, Thm. 11.74; KKMO07]
This retains the source's unrestricted positive loss, including coinciding
thresholds where strict NO still makes the promises disjoint.

**Proof sketch.** Jordan's strict sine inequality at θ − π/2 gives a positive
gap before losses. Choose a smaller loss below that gap, apply promise hardness
and the separating-language bridge, and use monotonicity of the NO set. -/
theorem maxCut_ug_hard_separating_language {θ δ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 2) Real.pi) (hδ : 0 < δ)
    (hUGC : UniqueGamesConjecture) (L : Language Bool)
    (hY : ∀ x, x ∈ maxCutYes ((1 - Real.cos θ) / 2) → x ∈ L)
    (hN : Disjoint (maxCutNo (θ / Real.pi + δ)) L) :
    Complexity.NPHard L := by
  have gap : θ / Real.pi < (1 - Real.cos θ) / 2 := by
    have hs := Real.mul_lt_sin (x := θ - Real.pi / 2) (by linarith [hθ.1]) (by linarith [hθ.2])
    rw [Real.sin_sub_pi_div_two] at hs
    field_simp [Real.pi_pos] at hs ⊢
    linarith
  obtain ⟨ε, hp, he⟩ := exists_between (lt_min hδ (sub_pos.mpr gap))
  obtain ⟨hd, hg⟩ := lt_min_iff.mp he
  apply (maxCut_ug_hard hθ hp (by linarith) hUGC).separating_language hY
  apply hN.mono_left
  intro x hx
  obtain ⟨E, hE, hn, ho⟩ := hx
  exact ⟨E, hE, hn, ho.trans (add_lt_add_left hd _)⟩

end BooleanAnalysis.GaussianSpace.UniqueGames
