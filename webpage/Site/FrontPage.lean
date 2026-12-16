import VersoBlog

open Verso Genre
open Blog hiding lean
open Site

#doc (Page) "TCSlib" =>

::::::htmlDiv (class := "home-hero")

An open-source library of theoretical computer science definitions and proofs built with [Lean 4](https://lean-lang.org)
and [Mathlib](https://leanprover-community.github.io/mathlib4_docs/).

:::::htmlDiv (class := "hero-actions")

::::html a (class := "hero-btn primary") (href := "/tcslib/theorems/")
:::html img (src := "/tcslib/static/arrow.svg") (alt := "") (width := "20") (height := "20")
:::
Browse theorems
::::

::::html a (class := "hero-btn secondary") (href := "/tcslib/blueprint/")
Read the blueprint
::::

:::::

::::::

# Formalization highlights

::::::html div (class := "research-layout") (id := "research-highlights")

:::::htmlDiv (class := "research-feature")

December 2026

*Boolean and Gaussian analysis*

Majority Is Stablest bounds the noise stability of low-influence
functions by comparison with Gaussian halfspaces. The invariance
principle compares the distributions of low-degree functions on the
Boolean cube and in Gaussian space.

::::htmlDiv (class := "feature-links")

[Gaussian applications](/tcslib/blueprint/chapter-gaussian-applications.html)

[The invariance principle](/tcslib/blueprint/chapter-invariance.html)

::::

:::::

:::::htmlDiv (class := "research-notes")

::::htmlDiv (class := "research-note")

December 2026

*Max-Cut approximation*

Goemans–Williamson Gaussian rounding and its expected-cut guarantee
from the semidefinite relaxation.

[Rounding guarantees in Lean](https://github.com/Shilun-Allan-Li/tcslib/blob/main/TCSlib/BooleanAnalysis/GaussianSpace/MaxCut/Guarantees.lean)

::::

::::htmlDiv (class := "research-note")

November 2026

*Arora–Barak formalization*

The deterministic time hierarchy, TQBF PSPACE-completeness, and NL = coNL.

[Chapter status and open obligations](https://github.com/Shilun-Allan-Li/tcslib/blob/main/TCSlib/Complexity/README.md#chapters-34-what-is-proved)

::::

:::::

::::::

# Explore the library

::::html div (class := "subject-row") (id := "boolean-analysis")

*Boolean function analysis*

Fourier analysis, hypercontractivity, influences, and noise stability.

[Explore Boolean analysis](https://github.com/Shilun-Allan-Li/tcslib/tree/main/TCSlib/BooleanAnalysis)

::::

::::html div (class := "subject-row") (id := "complexity-theory")

*Complexity theory*

Machine models, complexity classes, reductions, and hierarchy theorems.

[Explore complexity](https://github.com/Shilun-Allan-Li/tcslib/tree/main/TCSlib/Complexity)

::::

::::html div (class := "subject-row") (id := "cryptography")

*Cryptography*

Shamir secret sharing, RSA, Schnorr identification, and ongoing work on
secure multiparty computation.

[Explore cryptography](https://github.com/Shilun-Allan-Li/tcslib/tree/main/TCSlib/Cryptography)

::::

::::html div (class := "subject-row") (id := "coding-theory")

*Error-correcting codes*

Classical bounds, linear codes and the MacWilliams identity, and quantum bounds.

[Coding theory blueprint](/tcslib/blueprint/chapter-code-bounds.html)

::::

::::html div (class := "subject-row") (id := "information-theory")

*Information theory and hashing*

Finite distributions, statistical distance, and universal hashing.

[Universal hashing chapter](/tcslib/blueprint/chapter-hashing.html)

::::

# Autoformalization dataset

::::html div (class := "dataset-summary") (id := "autoformalization-dataset")

Informal statements and proof accounts paired with Lean statements, proofs,
dependencies, and source provenance from TCSlib and attributed external projects.

:::htmlDiv (class := "feature-links")

[Explore the dataset](/tcslib/dataset/)

[Read the pipeline guide](https://github.com/Shilun-Allan-Li/tcslib/blob/main/dataset/INSTRUCTIONS.md)

:::

::::

# Formalization tools

::::html div (class := "tool-list") (id := "formalization-tools")

[Have-to-Lemma](https://github.com/Shilun-Allan-Li/tcslib/blob/main/scripts/haves.py) extracts reusable lemmas and rechecks each rewrite in Lean.

[Proofmatch](https://github.com/Shilun-Allan-Li/tcslib/tree/main/proofmatch) matches informal statements and proofs to Lean declarations.

[Blueprint scripts](https://github.com/Shilun-Allan-Li/tcslib/tree/main/scripts) extract dependencies and validate blueprint entries.

::::

# Get started

::::html div (class := "feature-links") (id := "get-started")

[Clone on GitHub](https://github.com/Shilun-Allan-Li/tcslib)

[Install Lean](https://lean-lang.org/install/)

::::
