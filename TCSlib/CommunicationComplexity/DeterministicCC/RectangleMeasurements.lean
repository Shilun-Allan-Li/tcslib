/-
Copyright (c) 2026 pjscruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pjscruggs
-/

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

/-!
# Rectangle measurements of integer Gram matrices

A measurement sums entries of a rectangular submatrix. A fixed menu of allowed
row sets can be paired with every column set. Even if we additionally read
entire rows, a counting bound gives indistinguishable matrices with different
traces. The construction uses one signed vector.

## References

* [WX26] Ryan Williams and Zoe Xi, *Short Non-Interactive Proofs for Time-Space
  Computations*, ECCC TR26-378 (2026), §§3.4–3.5.
  https://eccc.weizmann.ac.il/report/2026/378/

The subset-sum measurements are motivated by [WX26, Definitions 3.12 and 3.17].
The two finite bounds below are derived here. They do not analyze the randomized
soundness of the protocol.
-/

open Finset
namespace CommunicationComplexity.Deterministic.RectangleMeasurements

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

private def bit (s : Finset I) (i : I) : ℤ := if i ∈ s then 1 else 0

/-- If the number of binary vectors exceeds the number of possible
observation records, some nonzero signed vector vanishes on every directly
read position and has zero sum over each specified set.

Counting argument for the subset tests of [WX26, §3.4]. Record each bit in
`seen` and each intersection size. Subtract two colliding indicator vectors
in an order that leaves a positive coordinate. -/
theorem exists_signed_kernel (A : J → Finset I) (seen : Finset I)
    (few : 2 ^ seen.card * (Fintype.card I + 1) ^ Fintype.card J < 2 ^ Fintype.card I) :
    ∃ (u : I → ℤ) (p : I), u p = 1 ∧ (∀ i, |u i| ≤ 1) ∧
      (∀ i ∈ seen, u i = 0) ∧ ∀ j, ∑ i ∈ A j, u i = 0 := by
  classical
  let counts := fun (s : Finset I) (j : J) =>
    (⟨((A j) ∩ s).card, Nat.lt_succ_of_le (card_le_univ _)⟩ : Fin (Fintype.card I + 1))
  let code := fun s : Finset I => ((fun i : ↥seen => decide (i.val ∈ s)), counts s)
  have bad : ¬ Function.Injective code := by
    intro hi
    have h := Fintype.card_le_of_injective code hi
    simp only [Fintype.card_finset, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at h
    exact few.not_ge h
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨s, t, eq, ne⟩ := bad
  obtain ⟨S, T, p, hp, hn, e⟩ : ∃ S T : Finset I, ∃ p, p ∈ S ∧ p ∉ T ∧ code S = code T := by
    by_cases h : s ⊆ t
    · have z : ¬ t ⊆ s := fun g => ne (Subset.antisymm h g)
      obtain ⟨p, a, b⟩ := not_subset.mp z
      exact ⟨t, s, p, a, b, eq.symm⟩
    obtain ⟨p, a, b⟩ := not_subset.mp h
    exact ⟨s, t, p, a, b, eq⟩
  refine ⟨fun i => bit S i - bit T i, p, by simp [bit, hp, hn], ?_, ?_, ?_⟩
  · intro i
    simp only [bit]
    split_ifs <;> decide
  · intro i hi
    have same := congrFun (congrArg Prod.fst e) (⟨i, hi⟩ : ↥seen)
    change decide (i ∈ S) = decide (i ∈ T) at same
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all only [bit,
      decide_true, decide_false, ite_true, ite_false, sub_self, Bool.true_eq_false, Bool.false_eq_true]
  intro j
  have count (U : Finset I) : (∑ i ∈ A j, bit U i) = (((A j) ∩ U).card : ℤ) := by
    unfold bit
    rw [← sum_filter, filter_mem_eq_inter]
    simp
  have same : ((A j) ∩ S).card = ((A j) ∩ T).card := congrArg Fin.val (congrFun (congrArg Prod.snd e) j)
  rw [sum_sub_distrib, count, count, same, sub_self]

/-- An integral rank-one Gram matrix, made from a difference of two binary labels,
can be invisible even when the other argument of a measured rectangle is arbitrary. Thus the all-zero matrix has identical answers and a different trace.

This is a finite obstruction for rectangle tests motivated by [WX26, §3.4].
Take the outer product of the signed vector with itself. Its trace counts
its nonzero coordinates. The quadratic form is a square and a rectangle
sum factors into the two corresponding subset sums. -/
theorem gram_gap (A : J → Finset I) (seen : Finset I)
    (few : 2 ^ seen.card * (Fintype.card I + 1) ^ Fintype.card J < 2 ^ Fintype.card I) :
    ∃ (s t : Finset I) (u : I → ℤ) (Z : I → I → ℤ),
      (∀ i, u i = (if i ∈ s then 1 else 0) - (if i ∈ t then 1 else 0)) ∧ (∀ i j, Z i j = u i * u j) ∧
      (0 < ∑ i, Z i i) ∧
      (∀ w : I → ℤ, 0 ≤ ∑ i, ∑ j, w i * Z i j * w j) ∧
      (∀ a, (a ⊆ seen ∨ ∃ k, a = A k) → ∀ b,
        (∑ i ∈ a, ∑ j ∈ b, Z i j) = 0 ∧ (∑ j ∈ b, ∑ i ∈ a, Z j i) = 0) := by
  obtain ⟨u, p, e, h, z, t⟩ := exists_signed_kernel A seen few
  refine ⟨univ.filter (fun i => u i = 1), univ.filter (fun i => u i = -1),
    u, fun i j => u i * u j, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro i
    have := abs_le.mp (h i)
    simp only [mem_filter, mem_univ, true_and]
    split_ifs <;> omega
  · change 0 < ∑ i, u i * u i
    exact sum_pos' (fun i _ => mul_self_nonneg (u i)) ⟨p, mem_univ _, by simp [e]⟩
  · intro w
    let f := fun i => w i * u i
    have eq : (∑ i, ∑ j, w i * (u i * u j) * w j) =
        (∑ i, f i) * (∑ j, f j) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by unfold f; ac_rfl
    exact eq.symm ▸ mul_self_nonneg (∑ i, f i)
  intro a ha b
  have zero : ∑ i ∈ a, u i = 0 := by
    rcases ha with sub | ⟨k, rfl⟩
    · exact sum_eq_zero fun i hi => z i (sub hi)
    exact t _
  simp [← mul_sum, ← sum_mul, zero]

end CommunicationComplexity.Deterministic.RectangleMeasurements
