/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.Bobkov
import Mathlib.Probability.Martingale.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# The stopped-walk claim in the source's Bobkov proof

## Main definitions

* `IsAbsorbedFairWalk`: the source walk specified by its initial value,
  adapted lattice path and conditional transition law. Filtrations, conditional
  expectation and submartingales use Mathlib's definitions.

## Main results

* `bobkov_walk_submartingale`: Claim 11.54 for any absorbed fair walk.
  The global two-point inequality handles every admissible step size, so
  the small-step threshold may be chosen independently of the margin.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.4, Claim 11.54 and equation (11.20).
-/

open MeasureTheory Filter
open scoped ProbabilityTheory

namespace BooleanAnalysis.GaussianSpace

/-- An absorbed fair walk starts at `a`, stays on the step-τ lattice in
`[a-b,a+b]`, and conditionally makes fair ±τ steps until an endpoint, where
it stays. The transition identity for bounded continuous tests specifies the
conditional probability law. [OD14, §11.4, walk preceding Claim 11.54] -/
structure IsAbsorbedFairWalk {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (Y : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (a b τ : ℝ) : Prop where
  /-- The source walk starts at its midpoint. -/
  initial : Y 0 =ᵐ[μ] fun _ => a
  /-- Each value is known at its time in the filtration. -/
  adapted : Adapted ℱ Y
  /-- The values stay on the lattice between the absorbing barriers. -/
  lattice : ∀ t, ∀ᵐ ω ∂μ,
    Y t ω ∈ Set.Icc (a - b) (a + b) ∧ ∃ z : ℤ, Y t ω = a + τ * z
  /-- The full past determines the symmetric next-step law through the current value. -/
  transition : ∀ (t : ℕ) (φ : BoundedContinuousFunction ℝ ℝ),
    μ[fun ω => φ (Y (t + 1) ω) | ℱ t] =ᵐ[μ]
      fun ω => if Y t ω = a - b ∨ Y t ω = a + b then φ (Y t ω)
        else (φ (Y t ω + τ) + φ (Y t ω - τ)) / 2

/-- An interior lattice point is at least one step away from either barrier.

**Proof sketch.** Divide the strict barrier inequalities by the positive step.
The resulting strict inequalities between integers leave a gap of at least one. -/
private lemma walk_neighbors {a b τ x : ℝ} (hτ : 0 < τ) (hm : ∃ m : ℕ, b = m * τ)
    (hx : x ∈ Set.Icc (a - b) (a + b)) (hz : ∃ z : ℤ, x = a + τ * z)
    (hint : ¬ (x = a - b ∨ x = a + b)) :
    x + τ ∈ Set.Icc (a - b) (a + b) ∧ x - τ ∈ Set.Icc (a - b) (a + b) := by
  obtain ⟨m, rfl⟩ := hm
  obtain ⟨z, rfl⟩ := hz
  have hlo : -(m : ℤ) < z := by
    suffices -(m : ℝ) < z by exact_mod_cast this
    apply lt_of_mul_lt_mul_left _ hτ.le
    linarith [lt_of_le_of_ne hx.1 (Ne.symm (mt Or.inl hint))]
  have hhi : z < (m : ℤ) := by
    suffices (z : ℝ) < m by exact_mod_cast this
    apply lt_of_mul_lt_mul_left _ hτ.le
    linarith [lt_of_le_of_ne hx.2 (mt Or.inr hint)]
  have hl : -(m : ℝ) ≤ z - 1 := by exact_mod_cast (show -(m : ℤ) ≤ z - 1 by omega)
  have hu : (z : ℝ) + 1 ≤ m := by exact_mod_cast (show z + 1 ≤ (m : ℤ) by omega)
  constructor <;> constructor <;>
    linarith [mul_le_mul_of_nonneg_left hl hτ.le, mul_le_mul_of_nonneg_left hu hτ.le]

/-- The two-point inequality carries the elapsed time along as a fixed coordinate.
[OD14, Claim 11.54]

**Proof sketch.** Append one copy of the step for each past time to both
endpoint lengths. The new step is already included in the two-point bound. -/
private lemma walk_midpoint (t : ℕ) (x τ : ℝ)
    (hp : x + τ ∈ Set.Icc (0 : ℝ) 1) (hm : x - τ ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (closedGaussianProfile x ^ 2 + τ ^ 2 * t) ≤
      (Real.sqrt (closedGaussianProfile (x + τ) ^ 2 + τ ^ 2 * ↑(t + 1)) +
        Real.sqrt (closedGaussianProfile (x - τ) ^ 2 + τ ^ 2 * ↑(t + 1))) / 2 := by
  have h := carried_midpoint (fun _ : Fin t => τ) (fun _ => 0) _ _ _
    (closedGaussianProfile_nonneg x) (bobkov_two_point x τ hp hm)
  simp only [add_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Real.sq_sqrt (by positivity : 0 ≤ closedGaussianProfile (x + τ) ^ 2 + τ ^ 2),
    Real.sq_sqrt (by positivity : 0 ≤ closedGaussianProfile (x - τ) ^ 2 + τ ^ 2)] at h
  push_cast
  convert h using 1 <;> ring_nf

/-- A continuous test can be used in the transition law on a compact interval
by first projecting its argument onto that interval. -/
private lemma walk_test {l r : ℝ} (hlr : l ≤ r) {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ φ : BoundedContinuousFunction ℝ ℝ, Set.EqOn φ g (Set.Icc l r) := by
  let f : C(Set.Icc l r, ℝ) := ⟨fun x => g x, hg.comp continuous_subtype_val⟩
  refine ⟨(BoundedContinuousFunction.mkOfCompact f).compContinuous
    ⟨Set.projIcc l r hlr, continuous_projIcc⟩, ?_⟩
  intro x hx
  change g (Set.projIcc l r hlr x) = g x
  rw [Set.projIcc_of_mem hlr hx]

/-- Continuous tests that increase at the barriers and satisfy the interior
midpoint inequality give a submartingale along the walk. [OD14, Claim 11.54]

**Proof sketch.** Compactness gives integrability and allows us to replace
each test by a bounded one agreeing on the walk interval. At an interior
lattice site both neighbors remain in this interval. The transition law
therefore gives precisely the one-step bound required by the discrete
submartingale criterion. -/
private lemma IsAbsorbedFairWalk.submartingale_of_midpoint
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ} {a b τ : ℝ}
    (hY : IsAbsorbedFairWalk Y ℱ μ a b τ) (hb : 0 < b) (hτ : 0 < τ)
    (hm : ∃ m : ℕ, b = m * τ) (g : ℕ → ℝ → ℝ) (hg : ∀ t, Continuous (g t))
    (hstop : ∀ t x, g t x ≤ g (t + 1) x)
    (hstep : ∀ t x, x + τ ∈ Set.Icc (a - b) (a + b) → x - τ ∈ Set.Icc (a - b) (a + b) →
      g t x ≤ (g (t + 1) (x + τ) + g (t + 1) (x - τ)) / 2) :
    Submartingale (fun t ω => g t (Y t ω)) ℱ μ := by
  refine submartingale_nat (fun t => (hg t).comp_stronglyMeasurable (hY.adapted t)) ?_ ?_
  · intro t
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := a - b) (b := a + b)).exists_bound_of_continuousOn
      (hg t).continuousOn
    refine (integrable_const M).mono'
      ((hg t).comp_stronglyMeasurable hY.adapted.stronglyMeasurable).aestronglyMeasurable ?_
    filter_upwards [hY.lattice t] with ω hω using hM _ hω.1
  · intro t
    obtain ⟨φ, hφ⟩ := walk_test (show a - b ≤ a + b by linarith) (hg (t + 1))
    have heq : (fun ω => g (t + 1) (Y (t + 1) ω)) =ᵐ[μ] fun ω => φ (Y (t + 1) ω) := by
      filter_upwards [hY.lattice (t + 1)] with ω hω using (hφ hω.1).symm
    refine EventuallyLE.trans ?_ ((condExp_congr_ae heq).trans (hY.transition t φ)).symm.le
    filter_upwards [hY.lattice t] with ω hω
    split_ifs with hend
    · rw [hφ hω.1]
      exact hstop t _
    · obtain ⟨hp, hn⟩ := walk_neighbors hτ hm hω.1 hω.2 hend
      rw [hφ hp, hφ hn]
      exact hstep t _ hp hn

/-- For a sufficiently small step, the Gaussian profile length with accumulated
time coordinate is a submartingale along an absorbed fair walk.
[OD14, Claim 11.54]
The condition `b=mτ` ensures that both absorbing endpoints lie on its lattice.
The filtration records the whole history, matching the source's conditional statement.

**Proof sketch.** At a stopped endpoint the time coordinate can only increase.
At an interior point apply the two-point Bobkov inequality with an additional
fixed Euclidean time coordinate, then use the fair conditional transition law.
Compactness gives integrability and bounded tests by projection. Iterate
the one-step conditional inequality through the filtration. -/
theorem bobkov_walk_submartingale :
    ∀ δ : ℝ, 0 < δ → ∃ τ0 : ℝ, 0 < τ0 ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
      (Y : ℕ → Ω → ℝ) (a b τ : ℝ),
      0 < b → 0 < τ → τ ≤ τ0 →
      δ ≤ a - b → a + b ≤ 1 - δ → (∃ m : ℕ, b = m * τ) →
      IsAbsorbedFairWalk Y ℱ μ a b τ →
        Submartingale
          (fun t ω => Real.sqrt (closedGaussianProfile (Y t ω) ^ 2 + τ ^ 2 * t)) ℱ μ := (by
  intro δ hδ
  refine ⟨1, zero_lt_one, ?_⟩
  intro Ω mΩ μ hμ ℱ Y a b τ hb hτ _ hlo hhi hm hY
  have hsub : Set.Icc (a - b) (a + b) ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc (hδ.le.trans hlo) (by linarith)
  refine hY.submartingale_of_midpoint hb hτ hm
    (fun t x => Real.sqrt (closedGaussianProfile x ^ 2 + τ ^ 2 * t)) ?_ ?_ ?_
  · intro t
    exact ((continuous_closedGaussianProfile.pow 2).add continuous_const).sqrt
  · intro t x
    apply Real.sqrt_le_sqrt
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_succ t)) (sq_nonneg τ)) _
  · exact fun t x hp hn => walk_midpoint t x τ (hsub hp) (hsub hn)
)

end BooleanAnalysis.GaussianSpace
