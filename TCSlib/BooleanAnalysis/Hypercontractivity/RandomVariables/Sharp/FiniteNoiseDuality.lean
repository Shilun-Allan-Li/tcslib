/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TCSlib.BooleanAnalysis.Hypercontractivity.Products.Norms

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Finite-space noise duality

This module proves self-adjoint duality for finite weighted noise operators using
a scalar signed-power witness. The argument in Proposition 9.19
is used by Exercise 10.20 to obtain the `(2, q)` bound in Theorem 10.18; Exercise 10.19
supplies the surrounding finite-space reduction.

## Main definitions

No new definitions are introduced. The signed witness is a local expression in
`signed_power_dual`.

## Main results

* `signed_power_dual`: the pairing and conjugate-power identities for the signed witness
  `z * |z| ^ (q - 2)`, for every real `q > 2` and real `z`.
* `finite_noise_identities`: the second-moment and self-adjoint pairing identities for
  finite weighted noise.
* `finite_noise_duality`: conjugate-to-two contraction implies two-to-`q` contraction
  on the entire finite weighted function space.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014;
  May 2021 arXiv edition, Proposition 9.19 (proof), Theorem 10.18, and Exercises 10.19–10.20.
-/

open scoped BigOperators

namespace BooleanAnalysis.Hypercontractivity.SharpDiscrete

/-- For every real exponent `q > 2` and real number `z`, the signed witness
`g = z * |z| ^ (q - 2)` satisfies `z * g = |z| ^ q` and
`|g| ^ (q / (q - 1)) = |z| ^ q`, including when `z` is zero or negative.
This technical scalar identity isolates the Hölder equality calculation in
[OD14, Prop. 9.19 (proof)], used in [OD14, Ex. 10.20] toward [OD14, Thm. 10.18].

**Proof sketch.** Treat `z = 0` first; all relevant exponents are positive because
`q > 2`. Otherwise `|z| > 0`. Rewrite `z * z` as `|z|²` and add real exponents
to obtain the first identity. The real power of `|z|` is nonnegative, so taking the
absolute value of the witness gives `|g| = |z|^(q - 1)`. Multiply exponents and use
`(q - 1) * (q / (q - 1)) = q` to obtain the second identity. -/
theorem signed_power_dual (q : ℝ) (hq : 2 < q) (z : ℝ) :
    let g : ℝ := z * |z| ^ (q - 2)
    z * g = |z| ^ q ∧ |g| ^ (q / (q - 1)) = |z| ^ q := by
  exact FiniteNorms.signed_power_dual q (one_lt_two.trans hq) z


/-- For any finite family of real weights summing to one, the affine noise transform
`g i ↦ ρ * g i + (1 - ρ) * mg` has weighted second moment
`ρ² ∑ i, w i * (g i)² + (1 - ρ²) * mg²`, and moving this transform between
the two factors preserves their weighted pairing. Here `mf` and `mg` are
the weighted means of `f` and `g`.

These technical algebraic identities support the self-adjoint duality calculation in
[OD14, Prop. 9.19 (proof)] and [OD14, Ex. 10.20], in the finite-space setting of
[OD14, Ex. 10.19] and [OD14, Thm. 10.18]. The formulation allows signed weights
and arbitrary real noise parameters because positivity is unnecessary for these identities.

**Proof sketch.** Expand the square and distribute the finite sum. Factor out
the constant coefficients, replace the weighted sum of `g` by its mean, and
use total weight one to simplify the constant term. For the pairing identity,
expand both transforms and factor the resulting sums; both sides have the
same mixed moment and the same product of weighted means. -/
theorem finite_noise_identities {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∑ i, w i = 1) (ρ : ℝ) (f g : ι → ℝ) :
    let mf : ℝ := ∑ i, w i * f i
    let mg : ℝ := ∑ i, w i * g i
    (∑ i, w i * (ρ * g i + (1 - ρ) * mg) ^ 2) =
      ρ ^ 2 * (∑ i, w i * (g i) ^ 2) + (1 - ρ ^ 2) * mg ^ 2 ∧
    (∑ i, w i * (ρ * f i + (1 - ρ) * mf) * g i) =
      ∑ i, w i * f i * (ρ * g i + (1 - ρ) * mg) := by
  intro mf mg
  constructor
  · calc
      (∑ i, w i * (ρ * g i + (1 - ρ) * mg) ^ 2) =
          ∑ i, (ρ ^ 2 * (w i * (g i) ^ 2) +
            (2 * ρ * (1 - ρ) * mg) * (w i * g i) +
            ((1 - ρ) ^ 2 * mg ^ 2) * w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ρ ^ 2 * (∑ i, w i * (g i) ^ 2) +
          (2 * ρ * (1 - ρ) * mg) * mg + (1 - ρ) ^ 2 * mg ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw, mul_one]
        rfl
      _ = ρ ^ 2 * (∑ i, w i * (g i) ^ 2) +
          (1 - ρ ^ 2) * mg ^ 2 := by
        ring
  · calc
      (∑ i, w i * (ρ * f i + (1 - ρ) * mf) * g i) =
          ∑ i, (ρ * (w i * f i * g i) +
            ((1 - ρ) * mf) * (w i * g i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ρ * (∑ i, w i * f i * g i) + (1 - ρ) * mf * mg := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl
      _ = ρ * (∑ i, w i * f i * g i) + ((1 - ρ) * mg) * mf := by
        ring
      _ = ∑ i, (ρ * (w i * f i * g i) +
          ((1 - ρ) * mg) * (w i * f i)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl
      _ = ∑ i, w i * f i * (ρ * g i + (1 - ρ) * mg) := by
        apply Finset.sum_congr rfl
        intro i _
        ring

/-- On a finite probability space with nonnegative weights summing to one, let
`p = q / (q - 1)` for a real exponent `q > 2`. If the affine noise transform
`Tρ g i = ρ * g i + (1 - ρ) * ∑ j, w j * g j` has squared weighted `L²` norm
at most the squared weighted `Lᵖ` norm of every real function `g`, then the
squared weighted `Lᑫ` norm of `Tρ f` is at most the squared weighted `L²` norm
of every real function `f`.

This is the finite weighted form of the self-adjoint operator duality argument
in [OD14, Prop. 9.19 (proof)], used by [OD14, Ex. 10.20] toward
[OD14, Thm. 10.18], with the finite-space setting supplied by [OD14, Ex. 10.19].
The norms and noise transform are expanded into finite sums. The restriction to
finite real `q > 2` is retained from the intended application. Zero weights are
permitted, and the parameter `ρ` may be any real number because the implication
uses self-adjointness, which holds for every real `ρ`.

**Proof sketch.** Use the quadratic identity to express the assumed bound as a bound
on the squared second norm of the affine noise map. Take square roots, transfer the
bound to the conjugate exponents by weighted self-adjoint duality, then square again.
-/
theorem finite_noise_duality {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw_nonneg : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (q : ℝ) (hq : 2 < q) (ρ : ℝ)
    (hcontract : ∀ g : ι → ℝ,
      ρ ^ 2 * (∑ i, w i * (g i) ^ 2) +
          (1 - ρ ^ 2) * (∑ i, w i * g i) ^ 2 ≤
        (∑ i, w i * |g i| ^ (q / (q - 1))) ^ (2 / (q / (q - 1)))) :
    ∀ f : ι → ℝ,
      (∑ i, w i *
        |ρ * f i + (1 - ρ) * (∑ j, w j * f j)| ^ q) ^ (2 / q) ≤
        ∑ i, w i * (f i) ^ 2 := by
  intro f
  let p : ℝ := q / (q - 1)
  let T (g : ι → ℝ) (i : ι) := ρ * g i + (1 - ρ) * (∑ j, w j * g j)
  have hself (g h : ι → ℝ) :
      (∑ i, w i * T g i * h i) = ∑ i, w i * g i * T h i :=
    (finite_noise_identities w hw ρ g h).2
  have hsquare (r : ℝ) (g : ι → ℝ) :
      ((∑ i, w i * |g i| ^ r) ^ (1 / r)) ^ (2 : ℕ) =
        (∑ i, w i * |g i| ^ r) ^ (2 / r) := by
    rw [← Real.rpow_mul_natCast (FiniteNorms.weighted_abs_moment_nonneg w hw_nonneg r g)]
    congr 1
    push_cast
    ring
  have hcontract' (g : ι → ℝ) :
      (∑ i, w i * |T g i| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        (∑ i, w i * |g i| ^ p) ^ (1 / p) := by
    apply (sq_le_sq₀ (FiniteNorms.weighted_norm_nonneg w hw_nonneg 2 (T g))
      (FiniteNorms.weighted_norm_nonneg w hw_nonneg p g)).mp
    rw [hsquare, hsquare]
    simp only [div_self (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one, Real.rpow_two, sq_abs]
    exact (le_of_eq (finite_noise_identities w hw ρ f g).1).trans (hcontract g)
  have h22 : Real.HolderConjugate (2 : ℝ) 2 := by constructor <;> norm_num
  have h := pow_le_pow_left₀ (FiniteNorms.weighted_norm_nonneg w hw_nonneg q (T f))
    (FiniteNorms.selfAdjoint_norm_bound w hw_nonneg T hself h22 q
      (one_lt_two.trans hq) hcontract' f) 2
  rw [hsquare, hsquare] at h
  simpa only [T, div_self (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one, Real.rpow_two, sq_abs] using h


end BooleanAnalysis.Hypercontractivity.SharpDiscrete
