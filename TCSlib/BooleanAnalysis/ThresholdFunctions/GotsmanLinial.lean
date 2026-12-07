/-
Copyright (c) 2026 TCSlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TCSlib.BooleanAnalysis.ThresholdFunctions.Basic
import TCSlib.BooleanAnalysis.ThresholdFunctions.GotsmanLinial.Upstream.Main

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Total influence of polynomial threshold functions

## Contents

* `GotsmanLinial.Upstream.Main`: the vendored finite-matrix proof.

## Main definitions

No new definitions.

## Main results

* `polynomialThreshold_totalInfluence_le`: total influence is at most
  `8 * k * √n` for degree-at-most-`k` polynomial threshold functions.

## References

* [OAI26] OpenAI, *Average sensitivity of polynomial threshold functions*,
  25 September 2026, Theorem 1. The Apache-2.0 Lean proof from
  `openai/math`, commit `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`,
  is in `GotsmanLinial/Upstream`. The backport updates import paths and
  Mathlib API calls for the TCSlib toolchain.
-/

namespace BooleanAnalysis.ThresholdFunctions

open scoped BigOperators
open OAI.LeanBlast.GotsmanLinial (averageSensitivity averageSensitivity_eq_uniform
  sensitiveVertices cubeCoord IsMultilinear polynomialThreshold)

/-- For a sign-valued function, the squared change divided by four is the
indicator that an edge is sensitive. -/
private lemma totalInfluence_eq_averageSensitivity {n : ℕ} {f : BooleanFunc n}
    (hf : isPmOne f) : totalInfluence f = averageSensitivity f := by
  classical
  rw [averageSensitivity_eq_uniform]
  change (∑ i : Fin n, influence i f) = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [influence_eq, expect_eq_fintypeExpect, Fintype.expect_eq_sum_div_card]
  congr 1
  change _ = ((Finset.univ.filter fun x ↦ f x ≠ f (flipBit x i)).card : ℝ)
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases hf x with hx | hx <;> rcases hf (flipBit x i) with hy | hy <;> norm_num [hx, hy]

/-- Represent each Walsh character by a squarefree monomial. The coefficient
changes by `(-1)^|S|` because the two cube conventions use opposite signs.

**Proof sketch.** Use a zero-one exponent vector for each coordinate subset.
The sum has squarefree support, and terms above degree `k` have zero
coefficient. On the cube each signed monomial evaluates to the corresponding
Walsh character times its original coefficient. -/
private lemma exists_mvPolynomial_same_threshold {n k : ℕ} {f : BooleanFunc n}
    (hf : IsPolynomialThreshold f k) :
    ∃ q : MvPolynomial (Fin n) ℝ,
      IsMultilinear q ∧ q.totalDegree ≤ k ∧ polynomialThreshold q = f := by
  classical
  obtain ⟨p, hp, hpf⟩ := hf
  let exponents (S : Finset (Fin n)) := Finsupp.indicator S (fun _ _ ↦ (1 : ℕ))
  let term (S : Finset (Fin n)) :=
    MvPolynomial.monomial (exponents S) (p S * (-1 : ℝ) ^ S.card)
  refine ⟨∑ S : Finset (Fin n), term S, ?_, ?_, ?_⟩
  · intro m hm i
    obtain ⟨S, -, hS⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have hmS := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hS)
    rw [hmS]
    by_cases hi : i ∈ S <;> simp [exponents, Finsupp.indicator_apply, hi]
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro S _
    by_cases hS : S.card ≤ k
    · refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
      change (Finsupp.indicator S (fun _ _ ↦ (1 : ℕ))).sum (fun _ e ↦ e) ≤ k
      rw [Finsupp.sum_indicator_index (fun _ ↦ (1 : ℕ)) (fun _ _ ↦ rfl)]
      simpa using hS
    · simp [term, hp S (lt_of_not_ge hS)]
  · rw [← show p.threshold = f from hpf]
    funext x
    change thresholdSign (MvPolynomial.eval (cubeCoord x) _) =
      thresholdSign (∑ S : Finset (Fin n), p S * chiS S x)
    congr 1
    rw [MvPolynomial.eval_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    change MvPolynomial.eval (cubeCoord x) (term S) = p S * ∏ i ∈ S, boolToSign (x i)
    rw [MvPolynomial.eval_monomial,
      show exponents S = Finsupp.indicator S (fun _ _ ↦ (1 : ℕ)) from rfl,
      Finsupp.prod_indicator_index (fun _ ↦ (1 : ℕ)) (fun _ _ ↦ pow_zero _)]
    simp only [pow_one]
    rw [mul_assoc, ← Finset.prod_neg]
    congr 1
    exact Finset.prod_congr rfl (fun i _ ↦ by cases hi : x i <;> simp [cubeCoord, hi])

/-- A degree-at-most-`k` polynomial threshold function has total influence at
most `8 * k * √n`. [OAI26, Theorem 1]

The upstream Lean proof covers every natural dimension and degree, including zero.

**Proof sketch.** Translate the Walsh polynomial to an ordinary squarefree
polynomial with the same threshold on the cube. Identify total influence
with uniform average sensitivity and apply the upstream bound. -/
theorem polynomialThreshold_totalInfluence_le {n k : ℕ} {f : BooleanFunc n}
    (hf : IsPolynomialThreshold f k) : totalInfluence f ≤ 8 * (k : ℝ) * Real.sqrt n := by
  obtain ⟨p, hmulti, hdegree, rfl⟩ := exists_mvPolynomial_same_threshold hf
  rw [totalInfluence_eq_averageSensitivity (f := polynomialThreshold p)
    (fun x ↦ OAI.LeanBlast.GotsmanLinial.thresholdSign_cases (MvPolynomial.eval (cubeCoord x) p))]
  exact OAI.LeanBlast.GotsmanLinial.polynomialThreshold_averageSensitivity_le p hmulti hdegree

end BooleanAnalysis.ThresholdFunctions
