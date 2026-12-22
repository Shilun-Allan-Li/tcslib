/-
Copyright (c) 2026 pjscruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pjscruggs
-/

import TCSlib.BooleanAnalysis.ParityMoments.PointMass

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Parity moments of distributions on the Boolean cube

## Contents

* `PointMass` controls point masses and sampler hits by average absolute parity error.

## Main definitions

* `BooleanAnalysis.parityMoment` integrates a Walsh character against real masses.

## Main results

* `BooleanAnalysis.abs_sub_le_expect_abs_parityMoment_sub` compares two mass functions.
* `BooleanAnalysis.exists_eq_of_expect_abs_parity_sub_lt` transfers a hit.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014. Corrected edition, 2021, https://arxiv.org/abs/2105.10386.
-/
