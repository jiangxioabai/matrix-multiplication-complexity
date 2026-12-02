# Lean formalization

This Lean project verifies one central mathematical component from each of the
13 papers indexed on the [research website](https://jiangxioabai.github.io/matrix-multiplication-complexity/).
The theorem statements and proofs are in
[Papers.lean](./MatrixComplexityLean/Papers.lean), grouped by paper namespace;
the full coverage map is in [coverage.md](./coverage.md).

The selected lemmas cover exact kernel identities, normalized attention,
causality, finite-dimensional storage, verification reductions, and the
coefficient extractions used in the papers. They do not claim to prove every
asymptotic arithmetic-complexity theorem: border-rank extraction, circuit
models, definable selection, and the associated exponent arguments remain
outside this development.

## Build

From this directory, run:

```powershell
lake exe cache get
lake build
```

Lean and mathlib are pinned to version 4.34.1. The checked proofs use no
`sorry` and introduce no custom axioms.
