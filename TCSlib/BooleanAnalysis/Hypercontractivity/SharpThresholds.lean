/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Definitions
import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Biased
import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Notable
import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Booster
import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Sparsify
import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.LocalApproximation
import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Monotonize
import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.Positive
import TCSlib.BooleanAnalysis.Hypercontractivity.SharpThresholds.General

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Sharp thresholds

Definitions and proofs for boosters, pseudo-juntas, and sharp thresholds.

## Main definitions

Definitions live in the child modules.

## Main results

This facade exports the complete development in its folder.

## Contents

* `Definitions`: Booster and pseudo-junta predicates.
* `Biased`: Margulis–Russo, biased KKL and exponential threshold bounds.
* `Notable`: Moment estimates, counting and truncation for notable coordinates.
* `Booster`: Extraction of a signed booster from retained spectral mass.
* `Sparsify`: Penalized fitting of sums of local functions.
* `LocalApproximation`: Spectral truncation and projection for pseudo-juntas.
* `Monotonize`: Finite biased-cube shifts for locally determined functions.
* `Positive`: Monotone DNF approximation by positive certificates.
* `General`: Sharp-threshold and pseudo-junta theorems.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014, Chapters 9–10.
-/
