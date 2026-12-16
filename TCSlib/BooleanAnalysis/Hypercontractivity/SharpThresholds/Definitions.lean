/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.Hypercontractivity.Products.Basic
import TCSlib.BooleanAnalysis.Hypercontractivity.Cube.Basic
import TCSlib.BooleanAnalysis.Switching
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Monotone.Defs

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Boosters, pseudo-juntas, and sharp-threshold definitions

## Main definitions

* `IsBooster`: a restriction increasing or decreasing the mean by a signed amount.
* `IsPseudoJunta`: dependence on observations selected by local tests of bounded expected size.
* `thresholdCurve`, `IsIncreasing`, `IsTransitiveSymmetric`: biased threshold data.
* `IsGraphProperty`, `IsMonotoneDNF`: the syntax used in Friedgut's graph theorem.

## Main results

Observation agreement and locality under a one-coordinate change.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014;
  May 2021 arXiv edition, §8.4, Theorem 10.29, Definition 10.46, §10.5 and Exercise 10.39.
-/

open scoped BigOperators Classical

namespace BooleanAnalysis.Hypercontractivity

variable {n : ℕ}

universe u

/-- A restriction boosts the mean by at least the nonzero signed amount in its indicated
direction. The full input represents its restriction to `T`; outside values are ignored.
The definition extends the source's Boolean-function formula to real-valued functions.
[OD14, Def. 10.46] -/
def IsBooster {n : ℕ} (P : FiniteProduct.{u} n) (f : P.Point → ℝ)
    (T : Finset (Fin n)) (x : P.Point) (τ : ℝ) : Prop :=
  (0 < τ ∧ P.expect f + τ ≤ P.condExp T f x) ∨
    (τ < 0 ∧ P.condExp T f x ≤ P.expect f + τ)

/-- Triggered coordinates are the union of the domains of the local tests accepting the
input. [OD14, Ex. 10.39] -/
noncomputable def pseudoJuntaCoordinates {n m : ℕ} {P : FiniteProduct.{u} n}
    (J : Fin m → Finset (Fin n)) (trigger : Fin m → P.Point → Bool)
    (x : P.Point) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∃ j, trigger j x = true ∧ i ∈ J j)

/-- A pseudo-junta observation records values on triggered coordinates and masks the
others with `none`, thereby also recording the exposed set. [OD14, Ex. 10.39] -/
noncomputable def pseudoJuntaObservation {n m : ℕ} (P : FiniteProduct.{u} n)
    (J : Fin m → Finset (Fin n)) (trigger : Fin m → P.Point → Bool)
    (x : P.Point) : (i : Fin n) → Option (P.Ω i) :=
  fun i => if i ∈ pseudoJuntaCoordinates J trigger x then some (x i) else none

/-- A `K`-pseudo-junta is determined by locally triggered observations exposing at most
`K` coordinates in expectation. Every test depends only on its declared domain.
This specializes the source's arbitrary output codomain to real-valued functions.
[OD14, Ex. 10.39 and §10.5, Hatami's Theorem] -/
def IsPseudoJunta {n : ℕ} (P : FiniteProduct.{u} n) (h : P.Point → ℝ) (K : ℝ) : Prop :=
  ∃ (m : ℕ) (J : Fin m → Finset (Fin n)) (trigger : Fin m → P.Point → Bool)
    (g : ((i : Fin n) → Option (P.Ω i)) → ℝ),
    (∀ j, _root_.DependsOn (trigger j) (J j : Set (Fin n))) ∧
    (∀ x, h x = g (pseudoJuntaObservation P J trigger x)) ∧
    P.expect (fun x => ((pseudoJuntaCoordinates J trigger x).card : ℝ)) ≤ K

/-- For `0 ≤ p ≤ 1`, biased cube probability samples true independently with probability
`p` per coordinate. True represents the sign `-1` in the book's convention.
The formula extends polynomially to all real `p`; outside `[0,1]` it need not be a probability.
[OD14, §10.3, threshold setup] -/
noncomputable def biasedProbability {n : ℕ} (p : ℝ) (A : BoolCube n → Prop) : ℝ :=
  ∑ x : BoolCube n, (∏ i : Fin n, if x i then p else 1 - p) * cubeIndicator A x

/-- For `p ∈ [0,1]`, the threshold curve is the biased probability of a true output.
Outside that interval this definition is its polynomial extension. [OD14, Thm. 10.29] -/
noncomputable def thresholdCurve {n : ℕ} (f : BoolCube n → Bool) (p : ℝ) : ℝ :=
  biasedProbability p (fun x => f x = true)

/-- An increasing Boolean function remains true when false input coordinates become true.
[OD14, Thm. 10.29 and §10.5] This is monotonicity for the pointwise Boolean order. -/
abbrev IsIncreasing {n : ℕ} (f : BoolCube n → Bool) : Prop :=
  Monotone f

/-- Transitive symmetry means each coordinate can be moved to any other by a permutation
preserving the function. [OD14, Thm. 10.29] -/
def IsTransitiveSymmetric {n : ℕ} (f : BoolCube n → Bool) : Prop :=
  ∀ i j : Fin n, ∃ σ : Equiv.Perm (Fin n), σ i = j ∧
    ∀ x : BoolCube n, f (fun k => x (σ k)) = f x

/-- Biased total influence is `4p(1-p)` times the sum of pivotal probabilities, matching
the conditional-variance influence of the sign-valued function. [OD14, §8.4 and §10.3] -/
noncomputable def biasedTotalInfluence {n : ℕ} (p : ℝ) (f : BoolCube n → Bool) : ℝ :=
  4 * p * (1 - p) * ∑ i : Fin n,
    biasedProbability p (fun x =>
      f (Function.update x i false) ≠ f (Function.update x i true))

/-- An edge of a labeled simple graph is a two-element vertex set.
[OD14, §10.5, Friedgut's Sharp Threshold Theorem] -/
abbrev GraphEdge (v : ℕ) := {S : Finset (Fin v) // S.card = 2}

/-- A cube function on all graph edges is a graph property if vertex relabelings preserve
its value. The edge bijection excludes loops and repeated coordinates.
[OD14, §10.5, Friedgut's Sharp Threshold Theorem] -/
def IsGraphProperty {v n : ℕ} (edge : Fin n ≃ GraphEdge v)
    (f : BoolCube n → Bool) : Prop :=
  ∀ (σ : Equiv.Perm (Fin v)) (x y : BoolCube n),
    (∀ i j, (edge j).val = (edge i).val.image σ → y j = x i) → f y = f x

/-- A monotone DNF uses only positive literals in every term, reusing the repository syntax.
[OD14, §10.5, Friedgut's Sharp Threshold Theorem] -/
def IsMonotoneDNF {n : ℕ} (d : DNF n) : Prop := ∀ t ∈ d.terms, ∀ l ∈ t, l.neg = false

/-- An exposed coordinate belongs to the domain of an accepting test. [OD14, Ex. 10.39] -/
theorem mem_pseudoJuntaCoordinates_iff {m : ℕ} {P : FiniteProduct.{u} n}
    (J : Fin m → Finset (Fin n)) (trigger : Fin m → P.Point → Bool)
    (x : P.Point) (i : Fin n) :
    i ∈ pseudoJuntaCoordinates J trigger x ↔ ∃ j, trigger j x = true ∧ i ∈ J j := by
  simp [pseudoJuntaCoordinates]

/-- Changing one coordinate leaves observations unchanged if neither input exposes it.
[OD14, Ex. 10.39]

**Proof sketch.** Tests involving the coordinate reject both inputs. The remaining
tests see identical data, so both the exposed sets and the recorded values agree. -/
theorem pseudoJuntaObservation_eq_of_unexposed {m : ℕ} {P : FiniteProduct.{u} n}
    {J : Fin m → Finset (Fin n)} {trigger : Fin m → P.Point → Bool}
    (ht : ∀ j, _root_.DependsOn (trigger j) (J j : Set (Fin n)))
    {x y : P.Point} {i : Fin n} (hxy : ∀ k, k ≠ i → x k = y k)
    (hx : i ∉ pseudoJuntaCoordinates J trigger x)
    (hy : i ∉ pseudoJuntaCoordinates J trigger y) :
    pseudoJuntaObservation P J trigger x = pseudoJuntaObservation P J trigger y := by
  have he (j : Fin m) : trigger j x = trigger j y := by
    by_cases hij : i ∈ J j
    · have reject (z : P.Point) (hz : i ∉ pseudoJuntaCoordinates J trigger z) :
          trigger j z ≠ true :=
        fun h => hz ((mem_pseudoJuntaCoordinates_iff J trigger z i).mpr ⟨j, h, hij⟩)
      simp [Bool.eq_false_iff.mpr (reject x hx), Bool.eq_false_iff.mpr (reject y hy)]
    · exact ht j fun k hk => hxy k (by rintro rfl; exact hij hk)
  funext k
  simp only [pseudoJuntaObservation, mem_pseudoJuntaCoordinates_iff, he]
  split
  · rename_i hk
    rw [hxy k (by rintro rfl; exact hy ((mem_pseudoJuntaCoordinates_iff _ _ _ _).mpr hk))]
  · rfl

/-- The threshold curve sums the probabilities of the accepting inputs. [OD14, §8.4] -/
theorem thresholdCurve_eq_sum (f : BoolCube n → Bool) (p : ℝ) :
    thresholdCurve f p = ∑ x : BoolCube n,
      (∏ i, if x i then p else 1 - p) * (if f x then 1 else 0) := by
  simp only [thresholdCurve, biasedProbability, cubeIndicator_apply]
  exact Finset.sum_congr rfl fun x _ => by by_cases hx : f x = true <;> simp [hx]

/-- Symmetry permits moving any chosen coordinate to any other. [OD14, Thm. 10.29] -/
theorem isTransitiveSymmetric_iff (f : BoolCube n → Bool) :
    IsTransitiveSymmetric f ↔ ∀ i j : Fin n, ∃ σ : Equiv.Perm (Fin n), σ i = j ∧
      ∀ x : BoolCube n, f (fun k => x (σ k)) = f x := Iff.rfl

/-- A booster shifts the mean by at least the given signed amount. [OD14, Def. 10.46] -/
theorem isBooster_iff (P : FiniteProduct.{u} n) (f : P.Point → ℝ)
    (T : Finset (Fin n)) (x : P.Point) (τ : ℝ) :
    IsBooster P f T x τ ↔ (0 < τ ∧ P.expect f + τ ≤ P.condExp T f x) ∨
      (τ < 0 ∧ P.condExp T f x ≤ P.expect f + τ) := Iff.rfl

/-- Equal observations agree on the exposed set and its values. [OD14, Ex. 10.39] -/
theorem pseudoJuntaObservation_agree {m : ℕ} {P : FiniteProduct.{u} n}
    {J : Fin m → Finset (Fin n)} {trigger : Fin m → P.Point → Bool}
    {x y : P.Point} (h : pseudoJuntaObservation P J trigger x =
      pseudoJuntaObservation P J trigger y) {i : Fin n}
    (hi : i ∈ pseudoJuntaCoordinates J trigger x) : x i = y i := by
  have he := congrFun h i
  simp only [pseudoJuntaObservation, if_pos hi] at he
  split at he <;> simp_all

/-- Biased probability is the product-weighted sum of event indicators. [OD14, §8.4] -/
theorem biasedProbability_eq_sum (p : ℝ) (A : BoolCube n → Prop) :
    biasedProbability p A = ∑ x : BoolCube n,
      (∏ i, if x i then p else 1 - p) * (if A x then 1 else 0) := by
  simp only [biasedProbability, cubeIndicator_apply]

/-- Biased influence is the normalized sum of pivotal probabilities. [OD14, §8.4] -/
theorem biasedTotalInfluence_eq (p : ℝ) (f : BoolCube n → Bool) :
    biasedTotalInfluence p f = 4 * p * (1 - p) * ∑ i : Fin n,
      biasedProbability p (fun x =>
        f (Function.update x i false) ≠ f (Function.update x i true)) := rfl

/-- Monotone DNFs contain only positive literals. [OD14, §10.5] -/
theorem isMonotoneDNF_iff (d : DNF n) :
    IsMonotoneDNF d ↔ ∀ t ∈ d.terms, ∀ l ∈ t, l.neg = false := Iff.rfl

end BooleanAnalysis.Hypercontractivity
