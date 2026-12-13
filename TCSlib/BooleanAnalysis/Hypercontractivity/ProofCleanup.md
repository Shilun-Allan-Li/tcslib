# Proof simplification checklist

This checklist covers the Lean files under `Hypercontractivity/`.
A checked file has had a focused simplification pass. Further opportunities may still exist.
An unchecked file is due for a focused pass, even if it appeared in a directory-wide scan.

35 reviewed, 25 remaining, and 14 without completed proof declarations to simplify.

## Remaining proof files

- [ ] [Applications/KKL.lean](Applications/KKL.lean)
- [ ] [Applications/KKL/Basic.lean](Applications/KKL/Basic.lean)
- [ ] [Applications/KKL/DNF.lean](Applications/KKL/DNF.lean)
- [ ] [Applications/KKL/Junta.lean](Applications/KKL/Junta.lean)
- [ ] [Applications/KKL/Rounding.lean](Applications/KKL/Rounding.lean)
- [ ] [Applications/KKL/Threshold.lean](Applications/KKL/Threshold.lean)
- [ ] [Applications/LowDegree.lean](Applications/LowDegree.lean)
- [ ] [Concentration.lean](Concentration.lean)
- [ ] [Cube/Basic.lean](Cube/Basic.lean)
- [ ] [Cube/General/TwoPoint.lean](Cube/General/TwoPoint.lean)
- [ ] [Cube/Reverse/TwoPoint.lean](Cube/Reverse/TwoPoint.lean)
- [ ] [RandomVariables/Basic.lean](RandomVariables/Basic.lean)
- [ ] [RandomVariables/General.lean](RandomVariables/General.lean)
- [ ] [RandomVariables/Moments.lean](RandomVariables/Moments.lean)
- [ ] [RandomVariables/Norms.lean](RandomVariables/Norms.lean)
- [ ] [RandomVariables/Polynomial.lean](RandomVariables/Polynomial.lean)
- [ ] [RandomVariables/Sharp/FiniteLaw.lean](RandomVariables/Sharp/FiniteLaw.lean)
- [ ] [RandomVariables/Sharp/FiniteNoiseContraction.lean](RandomVariables/Sharp/FiniteNoiseContraction.lean)
- [ ] [RandomVariables/Sharp/FiniteNoiseOptimization.lean](RandomVariables/Sharp/FiniteNoiseOptimization.lean)
- [ ] [RandomVariables/Sharp/Parameters.lean](RandomVariables/Sharp/Parameters.lean)
- [ ] [RandomVariables/Sharp/TwoPointCalculus.lean](RandomVariables/Sharp/TwoPointCalculus.lean)
- [ ] [RandomVariables/Sharp/TwoPointContraction.lean](RandomVariables/Sharp/TwoPointContraction.lean)
- [ ] [RandomVariables/Symmetric.lean](RandomVariables/Symmetric.lean)
- [ ] [RandomVariables/Tensorization.lean](RandomVariables/Tensorization.lean)
- [ ] [Randomization/Centered.lean](Randomization/Centered.lean)

## Reviewed proof files

- [x] [Applications/Influence.lean](Applications/Influence.lean)
- [x] [Applications/KKL/Concentration.lean](Applications/KKL/Concentration.lean)
- [x] [Applications/KKL/Elementary.lean](Applications/KKL/Elementary.lean)
- [x] [Applications/SmallSetExpansion.lean](Applications/SmallSetExpansion.lean)
- [x] [Cube/Bonami.lean](Cube/Bonami.lean)
- [x] [Cube/Decomposition.lean](Cube/Decomposition.lean)
- [x] [Cube/EvenMoments.lean](Cube/EvenMoments.lean)
- [x] [Cube/FourthMoment.lean](Cube/FourthMoment.lean)
- [x] [Cube/General/Bounds.lean](Cube/General/Bounds.lean)
- [x] [Cube/General/Duality.lean](Cube/General/Duality.lean)
- [x] [Cube/General/Kernel.lean](Cube/General/Kernel.lean)
- [x] [Cube/General/Tensorization.lean](Cube/General/Tensorization.lean)
- [x] [Cube/OneBit.lean](Cube/OneBit.lean)
- [x] [Cube/Reverse/Basic.lean](Cube/Reverse/Basic.lean)
- [x] [Cube/Reverse/Extension.lean](Cube/Reverse/Extension.lean)
- [x] [Cube/Reverse/Holder.lean](Cube/Reverse/Holder.lean)
- [x] [Cube/Reverse/Tensorization.lean](Cube/Reverse/Tensorization.lean)
- [x] [Cube/Reverse/TwoFunction.lean](Cube/Reverse/TwoFunction.lean)
- [x] [MomentBounds.lean](MomentBounds.lean)
- [x] [Products/Applications.lean](Products/Applications.lean)
- [x] [Products/Applications/LowDegree.lean](Products/Applications/LowDegree.lean)
- [x] [Products/Basic.lean](Products/Basic.lean)
- [x] [Products/Comparison.lean](Products/Comparison.lean)
- [x] [Products/General.lean](Products/General.lean)
- [x] [Products/NoiseKernel.lean](Products/NoiseKernel.lean)
- [x] [Products/Norms.lean](Products/Norms.lean)
- [x] [Products/Tensorization.lean](Products/Tensorization.lean)
- [x] [RandomVariables/Discrete.lean](RandomVariables/Discrete.lean)
- [x] [RandomVariables/FiniteLaw.lean](RandomVariables/FiniteLaw.lean)
- [x] [RandomVariables/Sharp/FiniteNoiseDuality.lean](RandomVariables/Sharp/FiniteNoiseDuality.lean)
- [x] [RandomVariables/Sharp/TwoPointLaw.lean](RandomVariables/Sharp/TwoPointLaw.lean)
- [x] [Randomization/Basic.lean](Randomization/Basic.lean)
- [x] [Randomization/Contraction.lean](Randomization/Contraction.lean)
- [x] [Randomization/General.lean](Randomization/General.lean)
- [x] [Randomization/ProjectionBounds.lean](Randomization/ProjectionBounds.lean)

## Files without completed proof declarations to simplify

### Import facades

- [Applications.lean](Applications.lean)
- [Cube.lean](Cube.lean)
- [Cube/General.lean](Cube/General.lean)
- [Cube/Reverse.lean](Cube/Reverse.lean)
- [Products.lean](Products.lean)
- [RandomVariables.lean](RandomVariables.lean)
- [RandomVariables/Sharp.lean](RandomVariables/Sharp.lean)
- [Randomization.lean](Randomization.lean)
- [SharpThresholds.lean](SharpThresholds.lean)

### Definition files

- [Cube/Definitions.lean](Cube/Definitions.lean)
- [Parameters.lean](Parameters.lean)
- [Randomization/Definitions.lean](Randomization/Definitions.lean)
- [SharpThresholds/Definitions.lean](SharpThresholds/Definitions.lean)

### Existing proof placeholders

- [SharpThresholds/General.lean](SharpThresholds/General.lean)
