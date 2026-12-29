# On the Unrestricted I/O Complexity of Exact Softmax Attention

Tao Jiang and Minbo Gao (equal contribution)

[Read the preprint (PDF)](./paper.pdf)

<!-- lean:unrestricted-attention-io -->
[Lean formalization (.zip)](https://github.com/jiangxioabai/matrix-multiplication-complexity/releases/download/lean-v1.0.0/unrestricted-attention-io-lean.zip) · [Lean source](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/MatrixComplexityLean/ResultsAttentionIO.lean) · [Grade B coverage](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/coverage.md#unrestricted-attention-io)

The proofs use a spectral placement theorem over finite fields and the formula for sorted rectangular exponents.
<!-- /lean -->

## Main result

We study how much data exact softmax attention must move between fast and slow memory. For N queries and N keys of width N with a single scalar value per key, we give matching I/O exponents for straight-line algorithms with unrestricted local arithmetic and recomputation. Both bounds rely on results claimed in a recent preprint on matrix multiplication exponents. The reduction from attention to matrix multiplication does not depend on those results.

## Citation

```bibtex
@unpublished{jiang-gao-unrestricted-attention-io,
  title  = {On the Unrestricted {I/O} Complexity of Exact Softmax Attention},
  author = {Jiang, Tao and Gao, Minbo},
  note   = {Preprint}
}
```
