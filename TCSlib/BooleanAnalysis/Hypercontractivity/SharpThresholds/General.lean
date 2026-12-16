/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Definitions
import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Biased
import TCSlib.BooleanAnalysis.Hypercontractivity.Randomization.General
import TCSlib.BooleanAnalysis.Hypercontractivity.Cube.OneBit
import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Notable
import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Booster
import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.LocalApproximation
import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Positive

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Sharp thresholds and structural theorems

## Main definitions

Boosters, pseudo-juntas, and graph properties are defined in `SharpThresholds.Definitions`;
notable-coordinate families are in `Randomization.Definitions`.

## Main results

* `friedgut_kalai_sharp_threshold`: Theorem 10.29.
* `monotone_dnf_approximation`: the dimension-free DNF bound of [FM26].
* `friedgut_graph_sharp_threshold`: Friedgut's graph-property theorem.
* `bourgain_sharp_threshold`, `hatami_pseudo_junta`: the named theorems of §10.5.
* `bourgain_notable_coordinates`, `nonnotable_randomized_laplacian`: 10.47–10.48.

All constants are uniform over the product space and dimension. Heterogeneous products
extend the source's homogeneous presentation by the same coordinatewise argument.
The graph-property conclusion follows from a dimension-free DNF bound that
also applies without graph symmetry, using a finite shift argument based on [FM26].

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014;
  May 2021 arXiv edition, Theorem 10.29, §10.5, Theorem 10.47, Lemma 10.48 and Ex. 10.39.
* [Hat12] Hamed Hatami, *A structure theorem for Boolean functions with small total
  influences*, Annals of Mathematics 176 (2012), 509–533, Theorem 2.6.
* [FM26] Yuval Filmus and Dor Minzer, *On the Proof of Friedgut’s DNF Conjecture*,
  arXiv:2611.40054v1 (2026), §4.
-/

open scoped BigOperators Classical

namespace BooleanAnalysis.Hypercontractivity

variable {n : ℕ}

universe u

/-- An increasing nonconstant transitive-symmetric Boolean function has the specified
narrow threshold window about a critical probability at most one half, with absolute
constant `B`. [OD14, Thm. 10.29] The assumption `2≤n` resolves the source formula's
undefined `log n` denominator at dimension one; true denotes the book's output `-1`.

**Proof sketch.** Apply biased KKL and Margulis–Russo throughout the proposed window.
Compare `p log(1/p)` with its critical value, then integrate the differential inequalities
for the threshold curve and its complement on the two sides of criticality. -/
theorem friedgut_kalai_sharp_threshold :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (f : BoolCube n → Bool) (pc ε : ℝ),
      2 ≤ n → IsIncreasing f → IsTransitiveSymmetric f → (∃ x y, f x ≠ f y) →
      0 < pc → pc ≤ 1 / 2 → thresholdCurve f pc = 1 / 2 → 0 < ε → ε < 1 / 4 →
      let η := B * Real.log (1 / ε) * Real.log (1 / pc) / Real.log n
      η ≤ 1 / 2 → thresholdCurve f (pc * (1 - η)) ≤ ε ∧
        1 - ε ≤ thresholdCurve f (pc * (1 + η)) := (by
  obtain ⟨c, hc, hw⟩ := thresholdCurve_exponential_window
  refine ⟨1 / c, by positivity, ?_⟩
  intro n f pc ε hn hf hs _ hpc hpc' hmed hε hε' η hη
  have hN := Real.log_pos (show 1 < (n : ℝ) by exact_mod_cast hn)
  have hL := Real.log_pos ((one_lt_div hpc).mpr (show pc < 1 by linarith))
  have hE := Real.log_pos ((one_lt_div hε).mpr (show ε < 1 by linarith))
  have hscale : c * Real.log n * η / Real.log (1 / pc) = Real.log (1 / ε) := by
    dsimp [η]
    field_simp
  have hb := hw n f pc η hn hf hs hpc hpc' hmed (by dsimp [η]; positivity) hη
  dsimp only at hb
  rw [hscale, Real.exp_log (by positivity), mul_one_div, mul_one_div,
    div_le_iff₀ hε, div_le_iff₀ hε] at hb
  constructor <;> linarith [hb.1, hb.2]
)

/-- A Boolean function can charge each resampling change to a coordinate exposed
at either endpoint. [OD14, Ex. 10.39]

**Proof sketch.** The resampling pairing is at most two if either endpoint
exposes the coordinate and zero otherwise. Swapping the resampled coordinates
preserves the product law, giving two identical contributions. -/
private lemma influence_le_exposure (P : FiniteProduct.{u} n) (h : P.Point → ℝ)
    (hh : P.IsBoolean h) (A : P.Point → Finset (Fin n)) (i : Fin n)
    (he : ∀ x y : P.Point, (∀ k, k ≠ i → x k = y k) → i ∉ A x → i ∉ A y → h x = h y) :
    P.influence i h ≤ 4 * P.expect (fun x => if i ∈ A x then 1 else 0) := by
  let S := Finset.univ.erase i
  let a := fun x => if i ∈ A x then (1 : ℝ) else 0
  let z := fun x y : P.Point => fun k => if k ∈ S then x k else y k
  have hswap : P.expect (fun x => P.expect fun y => a (z x y)) = P.expect a := by
    simpa only [P.expect_const] using P.expect_swap_samples S (fun x _ => a x)
  rw [P.influence_eq_resampling]
  calc
    _ ≤ P.expect (fun x => P.expect fun y => 2 * (a x + a (z x y))) := by
      apply P.expect_mono
      intro x
      apply P.expect_mono
      intro y
      change h x * (h x - h (z x y)) ≤ _
      have hz : ∀ k, k ≠ i → x k = z x y k := fun k hk => by simp [z, S, hk]
      dsimp only [a]
      have hbound : h x * (h x - h (z x y)) ≤ 2 := by
        rcases hh x with h₁ | h₁ <;> rcases hh (z x y) with h₂ | h₂ <;> norm_num [h₁, h₂]
      split_ifs with hx hy hy
      · linarith
      · linarith
      · linarith
      · rw [he x _ hz hx hy]
        norm_num
    _ = _ := by
      simp only [P.expect_const_mul, P.expect_add, P.expect_const, hswap]
      change 2 * (P.expect a + P.expect a) = 4 * P.expect a
      ring

/-- A Boolean `K`-pseudo-junta has total influence at most `4K`.
[OD14, §10.5, discussion after Hatami's Theorem; Ex. 10.39]

**Proof sketch.** A resampled coordinate can change the output only if it is exposed
before or after resampling. Sum this probability bound over coordinates and use the
expected exposure-size bound. -/
theorem pseudo_junta_totalInfluence_le {n : ℕ} (P : FiniteProduct.{u} n)
    (h : P.Point → ℝ) (K : ℝ) (hh : P.IsBoolean h) (hJ : IsPseudoJunta P h K) :
    P.totalInfluence h ≤ 4 * K := (by
  obtain ⟨m, J, trigger, g, ht, hg, hK⟩ := hJ
  let A := pseudoJuntaCoordinates J trigger
  rw [P.totalInfluence_eq_sum]
  calc
    _ ≤ ∑ i, 4 * P.expect (fun x => if i ∈ A x then 1 else 0) := by
      apply Finset.sum_le_sum
      intro i _
      apply influence_le_exposure P h hh A i
      intro x y hxy hx hy
      rw [hg x, hg y, pseudoJuntaObservation_eq_of_unexposed ht hxy hx hy]
    _ = 4 * P.expect (fun x => ((A x).card : ℝ)) := by
      rw [← Finset.mul_sum, ← P.expect_sum Finset.univ
        (fun i x => if i ∈ A x then (1 : ℝ) else 0)]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hK (by norm_num)
)

/-- Noise damps each term of the local spectral mass. [OD14, Lem. 10.48] -/
private lemma randomized_laplacian_sq_le (P : FiniteProduct.{u} n)
    (f : P.Point → ℝ) (x : P.Point) (i : Fin n) (τ : ℝ)
    (hi : i ∉ notableCoordinates P f τ x) :
    cubeLpNorm 2 (fun r => randomization P (P.noise (2 / 5) (P.laplacian i f)) r x) ^ 2 ≤ τ := by
  rw [← Real.rpow_two, cubeLpNorm_rpow _ _ (by norm_num)]
  simp only [Real.rpow_two, sq_abs, randomization_pointwise_parseval]
  refine le_trans ?_ (lt_of_not_ge (mt (mem_notableCoordinates_iff P f τ x i).mpr hi)).le
  apply Finset.sum_le_sum
  intro S _
  rw [RandomizationAux.component_noise, RandomizationAux.component_laplacian]
  split
  · rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  · simp

/-- At an input where a coordinate is not notable, the noisy randomized Laplacian has
squared second norm at most `τ^(1/3)` times its `(4/3)`-moment.
[OD14, Lem. 10.48] This real-valued version requires no Boolean range hypothesis.

**Proof sketch.** Apply cube `(4/3,2)`-hypercontractivity. Split the resulting squared norm
into powers `2/3` and `4/3`, bound the former using the second norm, and apply Parseval
and the non-notability hypothesis. -/
theorem nonnotable_randomized_laplacian {n : ℕ} (P : FiniteProduct.{u} n)
    (f : P.Point → ℝ) (x : P.Point) (i : Fin n) (τ : ℝ)
    (hτ : 0 < τ) (hi : i ∉ notableCoordinates P f τ x) :
    let g := P.noise (2 / 5) (P.laplacian i f)
    let gr := fun r => randomization P g r x
    cubeLpNorm 2 (noiseOp (1 / Real.sqrt 3) gr) ^ 2 ≤
      τ ^ (1 / 3 : ℝ) * cubeLpNorm (4 / 3) gr ^ (4 / 3 : ℝ) := (by
  intro g gr
  have hnn (q : ℝ) (v : BooleanFunc n) : 0 ≤ cubeLpNorm q v :=
    Real.rpow_nonneg (expect_rpow_abs_nonneg q v) _
  have hhc : cubeLpNorm 2 (noiseOp (1 / Real.sqrt 3) gr) ≤ cubeLpNorm (4 / 3) gr := by
    change (expect (fun r => |noiseOp (1 / Real.sqrt 3) gr r| ^ (2 : ℝ))) ^ (1 / 2 : ℝ) ≤
      (expect (fun r => |gr r| ^ (4 / 3 : ℝ))) ^ (1 / (4 / 3) : ℝ)
    rw [show (1 / (4 / 3) : ℝ) = 3 / 4 by norm_num]
    simp only [Real.rpow_two, sq_abs]
    exact hypercontractivity_4_div_3_2 gr
  have hsmall : cubeLpNorm (4 / 3) gr ^ 2 ≤ τ :=
    (pow_le_pow_left₀ (hnn _ _) (lp_norm_mono (4 / 3) 2 (by norm_num)
      (by norm_num) gr) 2).trans (randomized_laplacian_sq_le P f x i τ hi)
  calc
    _ ≤ cubeLpNorm (4 / 3) gr ^ 2 := pow_le_pow_left₀ (hnn _ _) hhc 2
    _ = (cubeLpNorm (4 / 3) gr ^ 2) ^ (1 / 3 : ℝ) *
        cubeLpNorm (4 / 3) gr ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast_mul (hnn _ _), ← Real.rpow_add_of_nonneg (hnn _ _)
        (by positivity) (by positivity)]
      norm_num [Real.rpow_two]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_iff (sq_nonneg _) hτ.le (by norm_num : (0 : ℝ) < 1 / 3)).mpr hsmall)
      (Real.rpow_nonneg (hnn _ _) _)
)

/-- With threshold `exp(8 k)⁻⁶`, the cube root of the threshold pays for
spectral recovery and leaves one further inverse exponential. [OD14, Thm. 10.47] -/
private lemma missing_coordinate (P : FiniteProduct.{u} n) (f : P.Point → ℝ)
    (k : ℝ) (x : P.Point) (i : Fin n)
    (hi : i ∉ notableCoordinates P f (1 / Real.exp (8*k)^6) x) :
    (∑ S : Finset (Fin n), if i ∈ S ∧ (S.card : ℝ) ≤ k then P.component S f x ^ 2 else 0) ≤
      cubeLpNorm (4/3) (fun r => randomization P (P.noise (2/5) (P.laplacian i f)) r x) ^
        (4/3 : ℝ) / Real.exp (8*k) := by
  refine (Notable.recover P f x i k).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (nonnotable_randomized_laplacian P f x i _ (by positivity) hi) (Real.exp_pos _).le).trans ?_
  rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by positivity),
    show (↑(6 : ℕ) * (1/3) : ℝ) = 2 by norm_num, Real.rpow_two]
  field_simp
  exact le_rfl

/-- The notable-coordinate construction also controls the expected cover size,
and allows any cutoff above the influence-to-error ratio. [OD14, proof of Thm. 10.47]

**Proof sketch.** Use the randomized moment of each Laplacian to pay for
coordinates omitted before truncation. The counting and fourth moment estimates
control truncation. Add the influence tail above the cutoff. -/
private lemma notable_cover (P : FiniteProduct.{u} n) (f : P.Point → ℝ)
    (hf : P.IsBoolean f) {k ε : ℝ} (he : 0 < ε) (hi : P.totalInfluence f ≤ k * ε) :
    ∃ J : P.Point → Finset (Fin n),
      P.expect (fun x => ((J x).card : ℝ)) ≤ Real.exp (48*k) * P.totalInfluence f ∧
      (∀ x, ((J x).card : ℝ) ≤ Real.exp (80*k)) ∧
      (∀ x, ((notableFamily (J x) k).card : ℝ) ≤ Real.exp (81*k^2)) ∧
      P.expect (fun x => ∑ S : Finset (Fin n),
        if S ∈ notableFamily (J x) k then 0 else P.component S f x ^ 2) ≤ 2 * ε := by
  let m := fun (i : Fin n) (x : P.Point) =>
    cubeLpNorm (4/3) (fun r => randomization P (P.noise (2/5) (P.laplacian i f)) r x) ^
      (4/3 : ℝ)
  obtain ⟨J, hc, hJ, hmiss⟩ := Notable.truncation_with_count P f hf k m
    (fun i x => Real.rpow_nonneg (Real.rpow_nonneg (expect_rpow_abs_nonneg _ _) _) _)
    (Notable.moment P f hf) (missing_coordinate P f k)
  exact ⟨J, hc, hJ, fun x => Notable.family_card (J x) k (hJ x),
    Notable.combine_le P f ε he k hi J hmiss⟩

/-- A Boolean function admits input-dependent coordinate sets of size `exp(O(k))`
retaining all but `2ε` expected squared-component mass, for `k=I[f]/ε`. Each retained
family has size `exp(O(k²))`. [OD14, Thm. 10.47]

**Proof sketch.** Discard degrees above `k` using the influence tail bound. Define notable
coordinates by pointwise spectral influence and use randomized hypercontractivity to
bound omitted mass. Truncate unusually large sets using Markov and fourth moments;
count their subsets of size at most `k`. -/
theorem bourgain_notable_coordinates : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (n : ℕ) (P : FiniteProduct.{u} n) (f : P.Point → ℝ) (ε : ℝ),
      P.IsBoolean f → 0 < ε → ε < 1 / 2 →
      let k := P.totalInfluence f / ε
      ∃ J : P.Point → Finset (Fin n),
        (∀ x, ((J x).card : ℝ) ≤ Real.exp (C * k)) ∧
        (∀ x, ((notableFamily (J x) k).card : ℝ) ≤ Real.exp (D * k ^ 2)) ∧
        P.expect (fun x => ∑ S : Finset (Fin n),
          if S ∈ notableFamily (J x) k then 0 else P.component S f x ^ 2) ≤ 2 * ε := (by
  refine ⟨80, 81, by norm_num, by norm_num, ?_⟩
  intro n P f ε hf hε _ k
  obtain ⟨J, _, hJ⟩ := notable_cover P f hf (k := k) hε (div_mul_cancel₀ _ hε.ne').symm.le
  exact ⟨J, hJ⟩
)

/-- A Boolean function of influence at most `K` and variance at least `0.01` has, with
appreciable probability, a restriction to `O(K)` coordinates boosting its mean in one
fixed signed direction by at least `exp(-O(K²))`.
[OD14, §10.5, Bourgain's Sharp Threshold Theorem]

**Proof sketch.** Use Theorem 10.47 at a small fixed error. Positive variance forces
nonempty retained components to carry mass, so some component is large on many inputs.
Inclusion-exclusion gives a small booster; choose the more frequent direction. -/
theorem bourgain_sharp_threshold : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (n : ℕ) (P : FiniteProduct.{u} n) (f : P.Point → ℝ) (K : ℝ),
      P.IsBoolean f → P.totalInfluence f ≤ K → (1 / 100 : ℝ) ≤ P.variance f →
      ∃ τ : ℝ, Real.exp (-C * K ^ 2) ≤ |τ| ∧
        |τ| ≤ P.prob (fun x => ∃ T : Finset (Fin n),
          (T.card : ℝ) ≤ D * K ∧ IsBooster P f T x τ) := (by
  obtain ⟨_, D, _, hD, hnotable⟩ := bourgain_notable_coordinates.{u}
  refine ⟨(D + 10) * 400 ^ 2, 400, by positivity, by norm_num, ?_⟩
  intro n P f K hf hK hv
  let k := P.totalInfluence f / (1 / 400)
  have hk : 4 ≤ k := by
    dsimp [k]
    linarith [Notable.variance_le_influence P f]
  have hkK : k ≤ 400 * K := by dsimp [k]; linarith
  obtain ⟨J, _, hJ, herr⟩ := hnotable n P f (1 / 400) hf (by norm_num) (by norm_num)
  obtain ⟨τ, hτ, hp⟩ := Booster.extract P f hf hv hk J hJ
    (herr.trans (by norm_num))
  refine ⟨τ, ?_, hp.trans ?_⟩
  · rw [← hτ, Real.exp_le_exp, show -((D + 10) * 400 ^ 2) * K ^ 2 =
      -(D + 10) * (400 * K) ^ 2 by ring]
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (by linarith) hkK 2) (by linarith)
  · rw [P.prob_eq_expect, P.prob_eq_expect]
    apply P.expect_mono
    intro x
    split
    · next hx =>
        obtain ⟨T, hT, hb⟩ := hx
        rw [if_pos ⟨T, hT.trans hkK, hb⟩]
    · split <;> norm_num
)

/-- Every Boolean function of influence at most `K` is `ε`-close to a pseudo-junta
of expected width at most `exp(C K³/ε³)`, for an absolute `C`.
[OD14, §10.5, Hatami's Theorem]

**Proof sketch.** Retain significant low-degree components and expose their domains
through local tests. We use a different rounding argument from [Hat12, Thm. 2.6].
Project truncated components back onto their subspaces, expand into local terms,
and fit these terms with a penalty on the number of active tests. The expected
penalty bounds exposure, and rounding the fitted sum gives the Boolean output. -/
theorem hatami_pseudo_junta : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (P : FiniteProduct.{u} n) (f : P.Point → ℝ) (K ε : ℝ),
      P.IsBoolean f → 0 ≤ K → P.totalInfluence f ≤ K → 0 < ε →
      ∃ h : P.Point → ℝ, P.IsBoolean h ∧
        IsPseudoJunta P h (Real.exp (C * K ^ 3 / ε ^ 3)) ∧
        P.prob (fun x => f x ≠ h x) ≤ ε := (by
  refine ⟨321 * 8 ^ 3, by norm_num, ?_⟩
  intro n P f K ε hf _ hK hε
  rcases le_total 1 ε with he | he
  · exact LocalApproximation.constant P f hf (Real.exp_pos _).le (.inr he)
  let k := 8 * K / ε
  have hi : 8 * P.totalInfluence f ≤ k * ε :=
    (mul_le_mul_of_nonneg_left hK (by norm_num : (0 : ℝ) ≤ 8)).trans_eq
      (div_mul_cancel₀ _ hε.ne').symm
  rcases lt_or_ge k 1 with hk | hk
  · refine LocalApproximation.constant P f hf (Real.exp_pos _).le (.inl ?_)
    linarith [Notable.variance_le_influence P f, mul_lt_mul_of_pos_right hk hε]
  obtain ⟨J, hc, _, hJ, herr⟩ := notable_cover P f hf (k := k)
    (show 0 < ε / 8 by positivity) (by linarith)
  obtain ⟨h, hh, hp, _, he'⟩ := LocalApproximation.with_tests P f hf (K := K)
    hk le_rfl hε he hi J hJ hc herr
  exact ⟨h, hh, hp, he'⟩
)

/-- Every increasing Boolean function with bounded biased influence is close
to a monotone DNF of width depending only on the influence bound and error.
[FM26, Thm. 1.4] We only assert existence of a uniform width, using a weaker
quantitative estimate from the pseudo-junta argument.

**Proof sketch.** The local approximation to the sign encoding has tests of
uniformly bounded arity and bounded expected count. Spend half of the error
on this approximation and half on monotonizing and truncating its tests.
The shift argument is the discrete variant of [FM26, §4] in `Monotonize`. -/
theorem monotone_dnf_approximation :
    ∃ w : ℝ → ℝ → ℕ, ∀ (n : ℕ) (f : BoolCube n → Bool) (p K ε : ℝ),
      0 < p → p ≤ 1 / 2 → 0 < K → 0 < ε → ε < 1 → IsIncreasing f →
      biasedTotalInfluence p f ≤ K →
      ∃ d : DNF n, IsMonotoneDNF d ∧ d.width ≤ w K ε ∧
        biasedProbability p (fun x => f x ≠ d.eval x) ≤ ε := by
  let k := fun K ε : ℝ => 8 * (K + 1) / (ε/2)
  let W := fun K ε : ℝ => Real.exp ((321 * 8^3) * (K + 1)^3 / (ε/2)^3)
  refine ⟨fun K ε => ⌈Real.exp (k K ε) * W K ε / (ε/2)⌉₊, ?_⟩
  intro n f p K ε hp hp2 hK he he' hf hI
  have hp' : p < 1 := by linarith
  let P := biasedLaw n p hp hp'
  let F := fun x : P.Point => if f x then (1 : ℝ) else -1
  have hF : P.IsBoolean F := by intro x; cases h : f x <;> simp [F, h]
  have hk : 1 ≤ k K ε := (le_div_iff₀ (by positivity : 0 < ε/2)).mpr (by linarith)
  have hi : 8 * P.totalInfluence F ≤ k K ε * (ε/2) := by
    dsimp only [k, P, F]
    rw [biasedLaw_totalInfluence, div_mul_cancel₀ _ (by positivity)]
    linarith
  obtain ⟨J, hc, _, hJ, herr⟩ := notable_cover P F hF (k := k K ε)
    (by positivity : 0 < ε/2/8) (by linarith)
  obtain ⟨h, _, _, ht, ha⟩ := LocalApproximation.with_tests P F hF hk
    (le_refl (8 * (K + 1) / (ε/2))) (by positivity) (by linarith) hi J hJ hc herr
  exact Positive.of_tests hp hp' hp2 f hf (zero_lt_one.trans_le hk)
    (Real.exp_pos _) he h ht ha

/-- Increasing graph properties of bounded biased influence can be approximated by
monotone DNFs of width depending only on the influence bound and approximation error.
[OD14, §10.5, Friedgut's Sharp Threshold Theorem] Natural-valued width rounds up the
source's real bound; vertex count, edge count, and bias are uniformly quantified.

**Proof sketch.** Specialize the preceding monotone DNF approximation to the edge
cube. The argument via [FM26, §4] applies to arbitrary increasing functions and
therefore does not require the graph symmetry hypothesis. -/
theorem friedgut_graph_sharp_threshold :
    ∃ w : ℝ → ℝ → ℕ, ∀ (v n : ℕ) (edge : Fin n ≃ GraphEdge v)
      (f : BoolCube n → Bool) (p K ε : ℝ),
      0 < p → p ≤ 1 / 2 → 0 < K → 0 < ε → ε < 1 → IsIncreasing f →
      IsGraphProperty edge f → biasedTotalInfluence p f ≤ K →
      ∃ d : DNF n, IsMonotoneDNF d ∧ d.width ≤ w K ε ∧
        biasedProbability p (fun x => f x ≠ d.eval x) ≤ ε := (by
  obtain ⟨w, hw⟩ := monotone_dnf_approximation
  refine ⟨w, ?_⟩
  intro _ n _ f p K ε hp hp' hK hε hε' hf _ hI
  exact hw n f p K ε hp hp' hK hε hε' hf hI
)

end BooleanAnalysis.Hypercontractivity
