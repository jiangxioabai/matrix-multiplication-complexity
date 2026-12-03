# Reused Lean developments

## Exact square and rectangular exponents

The [OpenAI math repository at `3344da59991ed94f9ba711217b29c1d760badfa6`](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6)
provides proofs of `OAI.LinearAlgebra.SpectralBooks.square_exponent`,
`dual_exponent`, and `rectangular_exponent` in its
[ExactExponent module](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean).
These theorems give `ω = 9/4`, dual exponent `1/2`, and the rectangular
formula for formally correct division-free programs over every field. For
positive weights sorted as `x ≥ y ≥ z`, the formula is
`x + y + max(0, (x + y) * z − x * y)^2 / (4 * x * y * z)`.

The [rectangular consequences module](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Consequences.lean)
also provides asymptotic rank and border-rank bounds for weighted rectangular
matrix multiplication. Its rank model and its hypotheses on the weights
must be matched when applying these bounds to a paper's reduction.

The numerical exponent proofs are source references. The default Lake build
checks this repository's definitions and reductions. The upstream source uses
Lean 4.34.1 and the same Mathlib revision as this repository. Its
[comparator manifest](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.json)
maps the specifications to the proof module named above.

## Optional geometric border rank bridge

[RealBorderBridge.lean](./upstream/RealBorderBridge.lean) uses the actual
[upstream geometric border rank definition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/BorderRank.lean).
It transfers a real coefficientwise rank limit to
`GeometricBorderRankAtMost` and specializes this transfer to the local
matrix multiplication pairing. The last factor of the upstream tensor uses
the opposite coordinate order. In particular, multiplying an `m × n`
matrix by an `n × p` matrix corresponds to `matrixTensor ℝ n p m`. Both
checked adapter theorems depend on `propext`, `Classical.choice`, and
`Quot.sound`.

To reproduce the optional check, prepare a local checkout of
`openai/math` at the pinned revision above. From this `formalization`
directory, with the Mathlib cache available, run in PowerShell:

```powershell
lake build MatrixComplexityLean.AlgebraicBorderRank MatrixComplexityLean.CoefficientRankIndex
lake env pwsh -NoProfile -File ./upstream/VerifyRealBorderBridge.ps1 -UpstreamCheckout "path-to-checkout"
```

The script reuses the local Mathlib build, compiles the seven upstream modules
in the import closure of `SpectralBooks.BorderRank`, and checks the bridge.
Its upstream build output is cached under `.lake/upstream-border/`.

For the finite square lower bound, the bridge can be combined with
upstream's `geometricBorderRank_le_of_atMost`,
`asymptoticRank_le_geometricBorderRank`, and
`rpow_formalOmega_le_asymptoticRank`. Substituting `square_exponent` then
gives the numerical exponent. Those latter proof modules are outside the
optional bridge check.
[Border comparison](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/BorderComparison.lean) ·
[Square exponent and asymptotic rank](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/SquareExponent.lean)

## Earlier all-fields upper bound

The focused
[`matrix-multiplication-all-fields`](https://github.com/selanavot/matrix-multiplication-all-fields)
Lean project includes a formal proof of the all-fields matrix-multiplication
upper bound. Its theorem is
[`omega_le_nine_quarters`](https://github.com/selanavot/matrix-multiplication-all-fields/blob/620b5ed9405eff8c2ac780271b811e75ee088b76/lean/OAI/LinearAlgebra/MatrixMultiplication/AllFields.lean),
at pinned source commit
[`620b5ed9405eff8c2ac780271b811e75ee088b76`](https://github.com/selanavot/matrix-multiplication-all-fields/tree/620b5ed9405eff8c2ac780271b811e75ee088b76).
It proves that over every field the square arithmetic matrix-multiplication
exponent is at most `9/4`; it is an upper bound and does not establish equality.

This theorem is recorded as an external reference, not imported into this
project's build. The upstream dependency also compiles a large fixed-point
development with a broad Mathlib import. The upstream package provides exact
rank and arithmetic-program statements supporting its result, and its audit
documentation reports only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

The cited package uses Lean 4.34.1 and Mathlib commit
`d13f23b723b8a846827a245b89c10fc7d3f11612`, matching this project's toolchain
and Mathlib version. Its result does not prove the thirteen paper-specific
asymptotic theorems, border-rank lower bounds, or attention, sampling, memory,
verification, and learning reductions in this repository. Those remain
separate proof obligations here.
