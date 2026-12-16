/-
Copyright (c) 2026 TCSlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Owen McGinty
-/

import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.SDP
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.PowerBound
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.Balance
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.PowerScore
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.IntegerBalance
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.BalanceMachine
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.Solver
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.Input
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.GaussianRounding
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.GaussianSampler
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.FiniteRounding
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.IntegerRounding
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.Angles
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.Guarantees
import TCSlib.BooleanAnalysis.GaussianSpace.MaxCut.FiveCycle

set_option maxHeartbeats 0
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Gaussian rounding for Max-Cut

## Main definitions

The graph and SDP definitions are in `MaxCutDefinitions`, reusing the existing weighted graph model.

## Main results

The SDP relaxation bound, exact Gaussian rounding formula, Goemans–Williamson
approximation guarantees, and the five-cycle integrality gap are proved in the
modules below. The exact analytic optimizer is represented explicitly; the source
suppresses the additive tolerance for numerical SDP solving.

## Contents

* `MaxCut.SDP`: SDP attainment, feasible objective bounds, and the Max-Cut relaxation bound.
* `MaxCut.PowerBound`: Spectral estimates and progress under diagonal balancing.
* `MaxCut.Balance`: The diagonal update invariant and iteration bound.
* `MaxCut.PowerScore`: SDP error control for integer approximations of a balanced matrix power.
* `MaxCut.IntegerBalance`: Exact integer transfer tests, step counts, and solver correctness.
* `MaxCut.BalanceMachine`: Polynomial-time diagonal balancing with bounded matrix entries.
* `MaxCut.Solver`: Polynomial-time computation of approximate SDP rows.
* `MaxCut.Input`: Conversion from encoded edges to integer SDP rows.
* `MaxCut.GaussianRounding`: The normalized-angle disagreement probability and exact expected cut formula.
* `MaxCut.GaussianSampler`: Rational lookup tables coupled to standard Gaussian samples.
* `MaxCut.FiniteRounding`: Integer directions using a fixed number of random bits per coordinate.
* `MaxCut.IntegerRounding`: Polynomial-time evaluation of the integer rounding rule.
* `MaxCut.Angles`: The unique minimizing angle, its location, and the attained approximation ratio.
* `MaxCut.Guarantees`: The multiplicative approximation ratio and sharp threshold guarantee.
* `MaxCut.FiveCycle`: The exact cut and SDP optima and almost-sure optimal pentagram rounding.

## References

* [OD14] Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press,
  2014; May 2021 arXiv edition, §11.7, equations (11.34)–(11.36),
  Theorem 11.72 and Example 11.73.
* [GW95] M. Goemans and D. Williamson, Improved approximation algorithms for
  maximum cut and satisfiability problems using semidefinite programming,
  Journal of the ACM 42 (1995), 1115–1145.
-/
