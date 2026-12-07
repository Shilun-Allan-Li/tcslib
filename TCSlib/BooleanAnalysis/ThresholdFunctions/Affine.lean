/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TCSlib Contributors
-/

import TCSlib.BooleanAnalysis.ThresholdFunctions.Basic

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Affine changes of Boolean functions

## Main definitions

The existing Boolean functions and Fourier coefficients are reused.

## Main results

* `fourierCoeff_affine`: an affine change alters only the constant Fourier coefficient.
* `influence_affine`: influences scale by the square of the slope.
* `noiseStability_affine`: the exact stability formula for an affine change.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014, §§1.2, 2.1, 2.4.
-/

open scoped BigOperators

namespace BooleanAnalysis.ThresholdFunctions

variable {n : ℕ}

/-- An affine change scales the Fourier coefficients by its slope and adds its
intercept to the constant coefficient. [OD14, §1.2]

**Proof sketch.** Use linearity of expectation and orthogonality to the constant character. -/
lemma fourierCoeff_affine (a b : ℝ) (f : BooleanFunc n) (S : Finset (Fin n)) :
    fourierCoeff (fun x ↦ a * f x + b) S =
      a * fourierCoeff f S + b * (if S = ∅ then 1 else 0) := by
  have hc : expect (chiS S) = if S = ∅ then 1 else 0 := by
    simpa only [innerProduct_eq, chiS_empty, mul_one] using fourier_coeff_chi S ∅
  simp_rw [fourierCoeff_eq_expect, add_mul, mul_assoc, expect_add, expect_const_mul, hc]

/-- An affine change multiplies each coordinate influence by the square of its
slope. [OD14, §2.1] -/
lemma influence_affine (a b : ℝ) (f : BooleanFunc n) (i : Fin n) :
    influence i (fun x ↦ a * f x + b) = a ^ 2 * influence i f := by
  rw [influence_eq, influence_eq, ← expect_const_mul]
  congr 1
  funext x
  ring

/-- An affine change with slope `a` and intercept `b` has stability
`a² Stab(f) + 2ab E[f] + b²`. [OD14, §2.4]

**Proof sketch.** In the Fourier formula only the empty coefficient acquires an
additive term; separate it and expand its square. -/
lemma noiseStability_affine (ρ a b : ℝ) (f : BooleanFunc n) :
    noiseStability ρ (fun x ↦ a * f x + b) =
      a ^ 2 * noiseStability ρ f + 2 * a * b * expect f + b ^ 2 := by
  classical
  rw [noiseStability_eq, noiseStability_eq, stability_formula, stability_formula,
    Finset.mul_sum]
  simp_rw [fourierCoeff_affine]
  rw [Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ (∅ : Finset (Fin n))),
    Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ (∅ : Finset (Fin n)))]
  simp only [Finset.card_empty, pow_zero, one_mul, if_true, mul_one, fourierCoeff_empty]
  have hs : (∑ S ∈ Finset.univ \ {∅},
      ρ ^ S.card * (a * fourierCoeff f S + b * (if S = ∅ then 1 else 0)) ^ 2) =
      ∑ S ∈ Finset.univ \ {∅}, a ^ 2 * (ρ ^ S.card * fourierCoeff f S ^ 2) := by
    apply Finset.sum_congr rfl
    intro S hS
    have hne : S ≠ ∅ := by simpa using (Finset.mem_sdiff.mp hS).2
    rw [if_neg hne]
    ring
  rw [hs]
  ring

end BooleanAnalysis.ThresholdFunctions
