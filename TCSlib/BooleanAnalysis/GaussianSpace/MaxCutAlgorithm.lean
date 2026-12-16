/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.SDP
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.Guarantees
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.FiniteRounding
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.IntegerRounding
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.Input
import TCSlib.BooleanAnalysis.GaussianSpace.UniqueGames
import TCSlib.Complexity.TuringMachine.Encoding

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Finite-precision polynomial-time Max-Cut approximation

## Main definitions

No new computational model is introduced. A deterministic polynomial-time
transducer receives the existing paired input and a uniform polynomial-length
random string. Its output bits give the cut on the encoded finite edge list.

## Main results

Polynomial-time integer rounding with a linear random tape gives both the
ratio and Theorem 11.72's threshold guarantee for one machine.
The solver balances integer matrix powers to approximate the SDP optimum.
The source explicitly suppresses SDP numerical tolerance; these statements
retain it to make the finite binary machine claim precise.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.7, numerical-tolerance parenthesis preceding
  (11.34), equations (11.34)–(11.36), Theorem 11.72.
* [GW95] M. Goemans and D. Williamson, Improved approximation algorithms for
  maximum cut and satisfiability problems using semidefinite programming,
  Journal of the ACM 42 (1995), 1115–1145.
-/

namespace BooleanAnalysis.GaussianSpace.MaxCut

open UniqueGames Hypercontractivity ThresholdFunctions MeasureTheory

/-! ### Error bounds for approximate SDP solutions -/

/-- The supporting line bounds the rounding loss even when the SDP objective
falls short of the threshold. [OD14, Thm. 11.72, with explicit objective slack]

**Proof sketch.** Apply the supporting line to each endpoint angle. Multiply by
the edge weight and sum, using normalization for the constant term. -/
lemma gaussianRounding_support {n : ℕ} (G : WeightedDigraph (Fin n)) (hG : IsValid G)
    (U : Fin n → EuclideanSpace ℝ (Fin n)) (hU : IsSDPAssignment U)
    {θ : ℝ} (hθ : θ ∈ Set.Icc gwAngle Real.pi) :
    θ * Real.sin θ + Real.cos θ - 1 ≤
      (∫ g, cutValue G (gaussianRounding U g)
        ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure)) * (Real.pi * Real.sin θ)
        - 2 * sdpValue G U := by
  rw [integral_gaussianRounding G U hU, sdpValue.eq_def]
  generalize hc : θ * Real.sin θ + Real.cos θ - 1 = c
  calc
    c = (∑ v, ∑ w, G.edgeWeight v w) * c := by rw [hG.2.2.1, one_mul]
    _ ≤ _ := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
      let x := inner ℝ (U v) (U w)
      have hx : |x| ≤ 1 := by
        simpa only [hU v, hU w, one_mul] using abs_real_inner_le_norm (U v) (U w)
      have hs := gw_supporting_line hθ ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩
      rw [Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2] at hs
      calc
        _ ≤ G.edgeWeight v w * (Real.arccos x * Real.sin θ + x - 1) :=
          mul_le_mul_of_nonneg_left (by rw [← hc]; exact sub_le_sub hs le_rfl) (hG.1 v w)
        _ = _ := by
          dsimp only [x]
          field_simp
          ring

/-- A single positive SDP error suffices for every angle, including π.
[OD14, Thm. 11.72, with explicit additive tolerance]

**Proof sketch.** Clip the angle at a point b strictly below π, losing at
most half the tolerance. On the clipped interval sine is at least sin b,
so the supporting line absorbs an objective deficit of η π sin b / 4. -/
theorem gaussianRounding_threshold_precision (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (G : WeightedDigraph (Fin n)), IsValid G →
      ∀ U : Fin n → EuclideanSpace ℝ (Fin n), IsSDPAssignment U →
        sdpOptimum G - δ ≤ sdpValue G U →
        ∀ θ ∈ Set.Icc gwAngle Real.pi, (1 - Real.cos θ) / 2 ≤ sdpOptimum G →
          θ / Real.pi - η ≤ ∫ g, cutValue G (gaussianRounding U g)
            ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure) := by
  let b := max gwAngle (Real.pi - η / 2 * Real.pi)
  have hb : b < Real.pi :=
    max_lt gwAngle_location.2 (sub_lt_self _ (by positivity))
  have hb₀ : gwAngle ≤ b := le_max_left _ _
  have hs := Real.sin_pos_of_pos_of_lt_pi (gwAngle_spec.1.1.trans_le hb₀) hb
  refine ⟨η * Real.pi * Real.sin b / 4, by positivity, ?_⟩
  intro n G hG U hU hopt θ hθ hval
  let φ := min θ b
  have hφ : φ ∈ Set.Icc gwAngle Real.pi :=
    ⟨le_min hθ.1 hb₀, (min_le_right _ _).trans hb.le⟩
  have hsin := sin_antitone_upper_half (gwAngle_location.1.le.trans hφ.1) hb.le
    (show φ ≤ b from min_le_right _ _)
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (gwAngle_spec.1.1.le.trans hφ.1) hθ.2 (show φ ≤ θ from min_le_left _ _)
  have hclip : θ / Real.pi - η ≤ φ / Real.pi - η / 2 := by
    have : θ - η / 2 * Real.pi ≤ φ :=
      le_min (sub_le_self _ (by positivity))
        ((sub_le_sub hθ.2 le_rfl).trans (le_max_right _ _))
    field_simp
    linarith
  refine hclip.trans ?_
  apply le_of_mul_le_mul_right _ (mul_pos Real.pi_pos (hs.trans_le hsin))
  rw [sub_mul, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero]
  linarith only [gaussianRounding_support G hG U hU hφ, hopt, hval, hcos,
    mul_le_mul_of_nonneg_left hsin (mul_pos hη Real.pi_pos).le]

/-- The GW ratio lies in the unit interval. [OD14, (11.36)]
**Proof sketch.** Its minimizing angle has positive numerator and denominator,
and evaluating the ratio at π gives the upper bound. -/
lemma gwConstant_mem_unitInterval : gwConstant ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rw [gwConstant_eq]
    exact (div_pos (div_pos gwAngle_spec.1.1 Real.pi_pos)
      (div_pos (gwRatio_denominator_pos ⟨gwAngle_spec.1.1, gwAngle_spec.1.2.le⟩)
        (by norm_num))).le
  · have h := gwConstant_mul_one_sub_cos_le ⟨Real.pi_pos.le, le_rfl⟩
    rw [Real.cos_pi, div_self Real.pi_ne_zero] at h
    norm_num at h
    exact h

/-- One tolerance for the SDP objective and the expected rounding value
suffices for both algorithmic guarantees, uniformly in the graph and angle.
[OD14, (11.36) and Thm. 11.72, with numerical errors retained]

**Proof sketch.** Reserve half the error for finite sampling. Choose the SDP
precision small enough for the uniform angle estimate and at most half the
error, since multiplying by the GW constant cannot amplify it. -/
theorem goemans_williamson_precision (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (G : WeightedDigraph (Fin n)), IsValid G →
      ∀ U : Fin n → EuclideanSpace ℝ (Fin n), IsSDPAssignment U →
        sdpOptimum G - δ ≤ sdpValue G U →
        ∀ y : ℝ, (∫ g, cutValue G (gaussianRounding U g)
          ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure)) - δ ≤ y →
          gwConstant * optimum G - η ≤ y ∧
          ∀ θ ∈ Set.Icc gwAngle Real.pi, (1 - Real.cos θ) / 2 ≤ sdpOptimum G →
            θ / Real.pi - η ≤ y := by
  obtain ⟨ε, hε, hthreshold⟩ := gaussianRounding_threshold_precision (η / 2) (half_pos hη)
  refine ⟨min ε (η / 2), lt_min hε (half_pos hη), ?_⟩
  intro n G hG U hU hopt y hy
  have hδ := min_le_right ε (η / 2)
  constructor
  · have hgap : optimum G - sdpValue G U ≤ η / 2 := by
      linarith [optimum_le_sdpOptimum G hG]
    linarith only [mul_le_mul_of_nonneg_left hgap gwConstant_mem_unitInterval.1,
      mul_le_mul_of_nonneg_right gwConstant_mem_unitInterval.2 (half_pos hη).le,
      gaussianRounding_ratio G hG U hU, hδ, hy]
  · intro θ hθ hv
    have hε' := (sub_le_sub_left (min_le_left ε (η / 2)) (sdpOptimum G)).trans hopt
    linarith only [hthreshold G hG U hU hε' θ hθ hv, hδ, hy]

/-- A finite sampler loses at most δ in expectation if each pair's separation
probability falls short of its normalized angle by at most δ.
[OD14, (11.34)–(11.35), with additive sampling error]

**Proof sketch.** Exchange the uniform expectation with the edge sums.
Weight the individual inequalities and use that the weights sum to one. -/
lemma finiteRounding_of_pairwise {n m : ℕ} (G : WeightedDigraph (Fin n)) (hG : IsValid G)
    (U : Fin n → EuclideanSpace ℝ (Fin n)) (hU : IsSDPAssignment U)
    (F : BoolCube m → Fin n → Bool) {δ : ℝ}
    (hp : ∀ v w, Real.arccos (inner ℝ (U v) (U w)) / Real.pi - δ ≤
      expect (fun r => if F r v ≠ F r w then 1 else 0)) :
    (∫ g, cutValue G (gaussianRounding U g)
      ∂(Measure.pi fun _ : Fin n => standardGaussianMeasure)) - δ ≤
      expect (fun r => cutValue G (F r)) := by
  rw [integral_gaussianRounding G U hU, expect_eq_fintypeExpect]
  conv_lhs => rhs; rw [← one_mul δ, ← hG.2.2.1]
  simp only [cutValue.eq_def, Finset.expect_sum_comm, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← mul_sub]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
  have h := mul_le_mul_of_nonneg_left (hp v w) (hG.1 v w)
  simpa only [expect_eq_fintypeExpect, Finset.mul_expect, mul_ite, mul_one, mul_zero] using h

/-- Every successful parse identifies the two-entry rows and excludes loops.
**Proof sketch.** Invert the row parser one edge at a time. -/
private lemma parsed_edges {bits : List Bool} {E : List (ℕ × ℕ)}
    (hp : parseMaxCut bits = some E) :
    ∃ rows, parseNatRows bits = some rows ∧
      rows = E.map (fun e => [e.1, e.2]) ∧ ∀ e ∈ E, e.1 ≠ e.2 := by
  rw [parseMaxCut.eq_def] at hp
  cases hr : parseNatRows bits with
  | none => simp [hr] at hp
  | some rows =>
    simp [hr] at hp
    refine ⟨rows, rfl, ?_⟩
    clear hr
    induction rows generalizing E with
    | nil => simp at hp; simp [hp]
    | cons row rows ih =>
      rw [List.mapM_cons] at hp
      cases he : parseMaxCutEdge row with
      | none => simp [he] at hp
      | some e =>
        cases ht : rows.mapM parseMaxCutEdge with
        | none => simp [he, ht] at hp
        | some es =>
          simp [he, ht] at hp
          subst E
          obtain ⟨rfl, hloop⟩ := ih ht
          match row with
          | [u, v] =>
            simp [parseMaxCutEdge.eq_1] at he
            obtain ⟨huv, rfl⟩ := he
            exact ⟨rfl, List.forall_mem_cons.mpr ⟨huv, hloop⟩⟩
          | [] | [_] | _ :: _ :: _ :: _ => simp [parseMaxCutEdge.eq_def] at he

/-- A nonempty decoded edge list gives a valid weighted graph.
[OD14, §11.7, random-edge convention] -/
lemma isValid_of_parseMaxCut {bits : List Bool} {E : List (ℕ × ℕ)}
    (hp : parseMaxCut bits = some E) (hne : E ≠ []) : IsValid (maxCutGraph E) := by
  obtain ⟨_, _, _, h⟩ := parsed_edges hp
  exact maxCutGraph_valid E hne h

/-- The unary endpoint encoding bounds the number of vertex slots by the
input length. [OD14, §11.7, explicit encoding convention]
**Proof sketch.** The parsed rows preserve the CNF variable indices.
Consequently the decoder's variable-count bound applies directly. -/
lemma maxCutVertexBound_le_length {bits : List Bool} {E : List (ℕ × ℕ)}
    (hp : parseMaxCut bits = some E) : maxCutVertexBound E ≤ bits.length := by
  obtain ⟨rows, hr, he, _⟩ := parsed_edges hp
  rw [parseNatRows.eq_def] at hr
  cases hx : Std.Sat.CNF.parse bits with
  | none => simp [hx] at hr
  | some φ =>
    simp [hx] at hr
    obtain ⟨_, rfl⟩ := hr
    refine le_trans (le_of_eq ?_) (Std.Sat.CNF.numVars_decode_le bits)
    rw [maxCutVertexBound.eq_def, Std.Sat.CNF.parse_repr hx, Std.Sat.CNF.decode_serialize,
      Std.Sat.CNF.numVars.eq_def, Std.Sat.CNF.numVars.eq_def]
    have h := congrArg (List.flatMap fun row : List ℕ => row.map (· + 1)) he
    simpa [List.flatMap_map, List.map_map, Function.comp_def] using
      congrArg (List.foldr max 0) h.symm

/-- On every nonempty decoded input, a finite-bit cut sampler meeting uniform
SDP and pairwise rounding tolerances satisfies both GW bounds.
[OD14, (11.34)–(11.36) and Thm. 11.72, with numerical errors retained]
This criterion makes no claim about the cost of producing the sampled cut.

**Proof sketch.** Choose the common precision before seeing the input. The
decoded graph is valid, so summing the pairwise errors gives exactly the
expectation estimate required by the two precision bounds. -/
theorem goemans_williamson_finite (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {bits : List Bool} {E : List (ℕ × ℕ)},
      parseMaxCut bits = some E → E ≠ [] →
      ∀ {m : ℕ} (F : BoolCube m → Fin (maxCutVertexBound E) → Bool)
        (U : Fin (maxCutVertexBound E) → EuclideanSpace ℝ (Fin (maxCutVertexBound E))),
        IsSDPAssignment U →
        sdpOptimum (maxCutGraph E) - δ ≤ sdpValue (maxCutGraph E) U →
        (∀ v w, Real.arccos (inner ℝ (U v) (U w)) / Real.pi - δ ≤
          expect (fun r => if F r v ≠ F r w then 1 else 0)) →
        gwConstant * optimum (maxCutGraph E) - η ≤
            expect (fun r => cutValue (maxCutGraph E) (F r)) ∧
          ∀ θ ∈ Set.Icc gwAngle Real.pi, (1 - Real.cos θ) / 2 ≤ sdpOptimum (maxCutGraph E) →
            θ / Real.pi - η ≤ expect (fun r => cutValue (maxCutGraph E) (F r)) := by
  obtain ⟨δ, hδ, h⟩ := goemans_williamson_precision η hη
  refine ⟨δ, hδ, ?_⟩
  intro bits E hp hne m F U hU hopt hpair
  have hG := isValid_of_parseMaxCut hp hne
  exact h _ hG U hU hopt _ (finiteRounding_of_pairwise _ hG U hU F hpair)

/-- Ignoring extra random bits preserves the uniform expectation.
**Proof sketch.** Split the word at the desired length and average over
the independent unused suffix. -/
lemma expect_prefix {m n : ℕ} (h : m ≤ n) (f : BooleanFunc m) :
    expect (n := n) (fun r => f (fun i => r (Fin.castLE h i))) = expect f := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  let e : BoolCube (m + l) ≃ BoolCube m × BoolCube l :=
    { toFun := fun r => (fun i => r (Fin.castAdd l i), fun i => r (Fin.natAdd m i))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun _ => Fin.append_castAdd_natAdd
      right_inv := by rintro ⟨a, b⟩; simp }
  rw [expect_eq_fintypeExpect, expect_eq_fintypeExpect,
    Fintype.expect_equiv e (fun r => f (fun i => r (Fin.castLE h i))) (fun p => f p.1) (fun _ => rfl),
    ← Finset.univ_product_univ, Finset.expect_product]
  simp

/-- Reading a full block never uses the default bit. -/
private lemma read_block {n k m : ℕ} (h : n * k ≤ m) (r : BoolCube m)
    (i : Fin n) (j : Fin k) :
    (List.ofFn r).getD (j.val + k * i.val) false =
      r (Fin.castLE h (finProdFinEquiv (i, j))) := by
  have hidx : j.val + k * i.val < m := (finProdFinEquiv (i, j)).isLt.trans_le h
  simp [List.getD_eq_getElem?_getD, hidx]
  rfl

/-- Positive rescaling of a row preserves the integer sign test. -/
private lemma integerCut_sign {n k m : ℕ} (h : n * k ≤ m) (z : BoolCube k → ℤ)
    (V : Fin n → Fin n → ℤ) (v : Fin n) (u : Fin n → ℝ)
    (hu : ∃ c : ℝ, 0 < c ∧ ∀ i, u i = c * V v i) (r : BoolCube m) :
    integerCut z V (List.ofFn r) v = decide (0 ≤ ∑ i, u i *
      (z (fun j => r (Fin.castLE h (finProdFinEquiv (i, j)))) : ℝ)) := by
  obtain ⟨c, hc, hu⟩ := hu
  rw [integerCut_eq]
  simp_rw [read_block h r, hu, mul_assoc, ← Finset.mul_sum]
  simp only [decide_eq_decide, mul_nonneg_iff_of_pos_left hc]
  norm_cast

/-- An integer rounding table achieves the target pairwise error on any
sufficiently long random tape. [OD14, (11.34), explicit bit bound]

**Proof sketch.** Use the first n blocks of the random word. Averaging
over all further bits changes nothing. Normalize each integer row by a
positive scale and apply the finite-direction estimate to the two unit rows. -/
lemma exists_integerCut_table (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (z : BoolCube k → ℤ), ∀ {n m : ℕ}, n * k ≤ m →
      ∀ (V : Fin n → Fin n → ℤ) (U : Fin n → EuclideanSpace ℝ (Fin n)),
        IsSDPAssignment U → (∀ v, ∃ c : ℝ, 0 < c ∧ ∀ i, U v i = c * V v i) →
        ∀ v w, Real.arccos (inner ℝ (U v) (U w)) / Real.pi - δ ≤
          expect (n := m) (fun r =>
            if integerCut z V (List.ofFn r) v ≠ integerCut z V (List.ofFn r) w
              then 1 else 0) := by
  obtain ⟨k, z, hz⟩ := exists_integer_direction δ hδ
  refine ⟨k, z, ?_⟩
  intro n m h V U hU hV v w
  have hunit (x : Fin n) : ∑ i, U x i ^ 2 = 1 := by
    simpa only [hU x, one_pow, Real.norm_eq_abs, sq_abs] using
      (EuclideanSpace.norm_sq_eq (U x)).symm
  have hin : inner ℝ (U v) (U w) = ∑ i, U v i * U w i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hin]
  refine (hz _ _ (hunit v) (hunit w)).trans_eq ?_
  rw [← expect_prefix h]
  simp_rw [integerCut_sign h z V v _ (hV v), integerCut_sign h z V w _ (hV w)]

/-- Once the normalized integer rows are close enough to the SDP optimum,
one fixed integer table achieves both guarantees with a linear random-bit
schedule on all nonempty inputs. [OD14, (11.36) and Thm. 11.72, with
finite sampling and explicit objective tolerance]

**Proof sketch.** Choose the objective tolerance and the table before the
input. The unary encoding leaves enough bits for one block per coordinate.
The pairwise error bound then supplies the finite-sampler criterion. -/
theorem goemans_williamson_integerCut (η : ℝ) (hη : 0 < η) :
    ∃ (δ : ℝ) (k : ℕ) (z : BoolCube k → ℤ), 0 < δ ∧
      ∀ {bits : List Bool} {E : List (ℕ × ℕ)}, parseMaxCut bits = some E → E ≠ [] →
      ∀ (V : Fin (maxCutVertexBound E) → Fin (maxCutVertexBound E) → ℤ)
        (U : Fin (maxCutVertexBound E) → EuclideanSpace ℝ (Fin (maxCutVertexBound E))),
        IsSDPAssignment U → (∀ v, ∃ c : ℝ, 0 < c ∧ ∀ i, U v i = c * V v i) →
        sdpOptimum (maxCutGraph E) - δ ≤ sdpValue (maxCutGraph E) U →
        let y := expect (n := k * (bits.length + 1) ^ 1) (fun r =>
          cutValue (maxCutGraph E) (integerCut z V (List.ofFn r)))
        gwConstant * optimum (maxCutGraph E) - η ≤ y ∧
          ∀ θ ∈ Set.Icc gwAngle Real.pi, (1 - Real.cos θ) / 2 ≤ sdpOptimum (maxCutGraph E) →
            θ / Real.pi - η ≤ y := by
  obtain ⟨δ, hδ, h⟩ := goemans_williamson_finite η hη
  obtain ⟨k, z, hz⟩ := exists_integerCut_table δ hδ
  refine ⟨δ, k, z, hδ, ?_⟩
  intro bits E hp hne V U hU hV hopt
  have hlen : maxCutVertexBound E * k ≤ k * (bits.length + 1) ^ 1 := by
    rw [pow_one, mul_comm k]
    exact Nat.mul_le_mul_right k (Nat.le_succ_of_le (maxCutVertexBound_le_length hp))
  exact h hp hne (fun r => integerCut z V (List.ofFn r)) U hU hopt
    (hz hlen V U hU hV)

/-! ### Polynomial-time guarantees -/

/-- On accepted inputs, the row parser recovers the original encoding.
Choose an inverse integer tolerance below the requested SDP error.
[OD14, §11.7, numerical tolerance preceding (11.34)] -/
private lemma solve_parsed (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    ∃ S : List Bool → List Bool, Complexity.PolyTimeComputable S ∧
      ∀ {bits : List Bool} {E : List (ℕ × ℕ)}, parseMaxCut bits = some E → E ≠ [] →
        ∃ (V : Fin (maxCutVertexBound E) → Fin (maxCutVertexBound E) → ℤ)
          (U : Fin (maxCutVertexBound E) → EuclideanSpace ℝ (Fin (maxCutVertexBound E))),
          S bits = IntegerRounding.encode k V ∧ IsSDPAssignment U ∧
          (∀ v, ∃ c : ℝ, 0 < c ∧ ∀ i, U v i = c * V v i) ∧
          sdpOptimum (maxCutGraph E) - δ ≤ sdpValue (maxCutGraph E) U := by
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hδ
  obtain ⟨S, hS, hs⟩ := Input.solve_encoded (Nat.succ_pos t) k
  refine ⟨S, hS, ?_⟩
  intro bits E hp hne
  obtain ⟨rows, hr, he, hloop⟩ := parsed_edges hp
  have hx : bits = encodeMaxCut E := by rw [parsed_rows hr, he, encodeMaxCut.eq_def]
  obtain ⟨V, U, ho, hU, hc, hopt⟩ := hs E hloop hne (isValid_of_parseMaxCut hp hne)
  refine ⟨V, U, by rw [hx, ho], hU, hc, ?_⟩
  push_cast at hopt
  exact le_trans (sub_le_sub_left ht.le _) hopt

/-- One polynomial-time machine achieves both randomized guarantees with
a linear random bit budget.
[OD14, (11.34)–(11.36) and Thm. 11.72, with explicit machine composition]

**Proof sketch.** Fix the required precision and the direction table before
calling the solver. Pair its output with the unchanged random tape and run
the integer rounding transducer. Its output has one bit per vertex, so the
default bit is never read. -/
theorem goemans_williamson_joint (η : ℝ) (hη : 0 < η) :
    ∃ A : List Bool → List Bool, Complexity.PolyTimeComputable A ∧
      ∃ k : ℕ, ∀ (bits : List Bool) (E : List (ℕ × ℕ)),
        parseMaxCut bits = some E → E ≠ [] →
        let y := expect (n := k * (bits.length + 1) ^ 1) (fun r =>
          cutValue (maxCutGraph E) (fun v =>
            (A (Turing.pairEncode bits (List.ofFn r))).getD v.val false))
        gwConstant * optimum (maxCutGraph E) - η ≤ y ∧
          ∀ θ ∈ Set.Icc gwAngle Real.pi, (1 - Real.cos θ) / 2 ≤ sdpOptimum (maxCutGraph E) →
            θ / Real.pi - η ≤ y := by
  obtain ⟨δ, k, z, hδ, h⟩ := goemans_williamson_integerCut η hη
  obtain ⟨S, hS, hs⟩ := solve_parsed δ hδ k
  obtain ⟨R, hR, hr⟩ := IntegerRounding.exists_rounding_machine z
  refine ⟨_, hR.comp (Complexity.polyTimeComputable_pairSndD.pairEncode
    (hS.comp Complexity.polyTimeComputable_pairFstD)), k, ?_⟩
  intro bits E hp hne
  obtain ⟨V, U, hout, hU, hV, hopt⟩ := hs hp hne
  simp only [Function.comp_apply, Complexity.pairFstD_pairEncode, Complexity.pairSndD_pairEncode,
    hout, hr, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt, dite_true,
    Fin.eta, Option.getD_some]
  exact h hp hne V U hU hV hopt

/-- For every additive tolerance there is a genuine polynomial-time randomized
algorithm achieving the Goemans–Williamson ratio up to that tolerance on every
nonempty encoded graph. [OD14, §11.7, equations (11.34)–(11.36); GW95]
The polynomial random-bit schedule is explicit and uniform in the input.
Output bits beyond the vertex bound are ignored; missing bits are `false`.

**Proof sketch.** Compute an SDP solution to a sufficiently small rational
additive error in polynomial time. Round using a finite-precision Gaussian
direction sampled from polynomially many random bits. Bound the rounding and
discretization errors uniformly and choose their precisions from the tolerance. -/
theorem goemans_williamson_polyTime (η : ℝ) (hη : 0 < η) :
    ∃ A : List Bool → List Bool, Complexity.PolyTimeComputable A ∧
      ∃ C k : ℕ, ∀ (bits : List Bool) (E : List (ℕ × ℕ)),
        parseMaxCut bits = some E → E ≠ [] →
          gwConstant * optimum (maxCutGraph E) - η ≤
            expect (n := C * (bits.length + 1) ^ k) (fun r =>
              cutValue (maxCutGraph E) (fun v =>
                (A (Turing.pairEncode bits (List.ofFn r))).getD v.val false)) := by
  obtain ⟨A, hA, k, h⟩ := goemans_williamson_joint η hη
  exact ⟨A, hA, k, 1, fun bits E hp hne => (h bits E hp hne).1⟩

/-- A uniform polynomial-time randomized algorithm realizes the threshold
guarantee of Theorem 11.72 up to arbitrary fixed additive tolerance.
[OD14, Thm. 11.72; GW95]
The program and its random-bit polynomial are independent of the comparison angle.

**Proof sketch.** Use a finite-precision optimizer and hyperplane rounding as
above. Clipping the comparison angle just below π bounds the slope of the
supporting line uniformly, so the same precision works for all angles. -/
theorem goemans_williamson_threshold_polyTime (η : ℝ) (hη : 0 < η) :
    ∃ A : List Bool → List Bool, Complexity.PolyTimeComputable A ∧
      ∃ C k : ℕ, ∀ (bits : List Bool) (E : List (ℕ × ℕ)),
        parseMaxCut bits = some E → E ≠ [] →
        ∀ θ : ℝ, θ ∈ Set.Icc gwAngle Real.pi →
          (1 - Real.cos θ) / 2 ≤ sdpOptimum (maxCutGraph E) →
          θ / Real.pi - η ≤
            expect (n := C * (bits.length + 1) ^ k) (fun r =>
              cutValue (maxCutGraph E) (fun v =>
                (A (Turing.pairEncode bits (List.ofFn r))).getD v.val false)) := by
  obtain ⟨A, hA, k, h⟩ := goemans_williamson_joint η hη
  exact ⟨A, hA, k, 1, fun bits E hp hne => (h bits E hp hne).2⟩

end BooleanAnalysis.GaussianSpace.MaxCut
