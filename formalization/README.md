# Lean formalization

This Lean project verifies one central mathematical component from each of the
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
The full coverage map is in [coverage.md](./coverage.md).

The selected lemmas cover exact kernel identities, normalized attention,
causality, finite-dimensional storage, verification reductions, coefficient
extractions, and a finite bilinear-algorithm model. The shared tensor module
proves a quadratic flattening lower bound for matrix-multiplication rank and
topological border rank. The papers' asymptotic lower bounds, paper-specific
circuit reductions, definable selection, and exponent arguments remain outside
this development.

## Build

From this directory, run:

```powershell
lake exe cache get
lake build
```

Lean and mathlib are pinned to version 4.34.1. The checked proofs use no
`sorry` and introduce no custom axioms.
