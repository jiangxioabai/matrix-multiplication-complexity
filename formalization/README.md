# Lean formalization

This Lean project verifies supporting mathematical results for all
13 papers indexed on the [research website](https://jiangxioabai.github.io/matrix-multiplication-complexity/).
The per-paper theorem statements and proofs are primarily in
[Papers.lean](./MatrixComplexityLean/Papers.lean), grouped by paper namespace.
The general tensor-power feature identity and weighted factorization are in
[PolynomialKernelFeatures.lean](./MatrixComplexityLean/PolynomialKernelFeatures.lean);
the quadratic-attention Gram factorization is in
[ExactPolynomialAttention.lean](./MatrixComplexityLean/ExactPolynomialAttention.lean).
The shared finite bilinear-algorithm model and entrywise matrix-product
decomposition are in
[BilinearAlgorithms.lean](./MatrixComplexityLean/BilinearAlgorithms.lean).
The topological-closure border-rank interface is in
[BorderRank.lean](./MatrixComplexityLean/BorderRank.lean).
Coefficient flattenings, their rank bound, and the resulting exact-rank and
topological border-rank lower bounds are in
[TensorRank.lean](./MatrixComplexityLean/TensorRank.lean).
[ArithmeticCircuits.lean](./MatrixComplexityLean/ArithmeticCircuits.lean) and
[ArithmeticCircuitDivision.lean](./MatrixComplexityLean/ArithmeticCircuitDivision.lean)
relate gate counts to exact tensor rank.
[AlgebraicBorderRank.lean](./MatrixComplexityLean/AlgebraicBorderRank.lean)
relates real topological closure to polynomial vanishing over the complex
numbers.
[AsymptoticCosts.lean](./MatrixComplexityLean/AsymptoticCosts.lean) transfers
exponents across reductions that satisfy the stated overhead bounds.

The [coverage table](./coverage.md) lists the results for each paper and the
remaining obligations. The [upstream notes](./upstream.md) record the matrix
multiplication exponent and rank theorems relevant to the reductions. The
development is working toward the complete asymptotic proofs.

## Build

From this directory, run:

```powershell
lake exe cache get
lake build
```

Lean and mathlib are pinned to version 4.34.1. The checked proofs use no
`sorry` and introduce no custom axioms.
