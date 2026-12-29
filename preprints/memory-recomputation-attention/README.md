# Memory–Recomputation Tradeoffs for Exact Attention Backpropagation

Tao Jiang and Minbo Gao (equal contribution)

[Read the preprint (PDF)](./paper.pdf)

<!-- lean:memory-recomputation-attention -->
[Lean formalization (.zip)](https://github.com/jiangxioabai/matrix-multiplication-complexity/releases/download/lean-v1.0.0/memory-recomputation-attention-lean.zip) · [Lean source](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/MatrixComplexityLean/ResultsMemoryRecomputation.lean) · [Grade A coverage](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/coverage.md#memory-recomputation-attention)

The symbolic tradeoff uses the paper’s assumptions. Corollary 2.5 retains the stated formula for rectangular exponents.
<!-- /lean -->

## Main result

We characterize the tradeoff between forward-pass storage and the cost of computing the gradient with respect to the values in exact softmax attention. In exact arithmetic circuits with exponential and logarithm gates, the optimal backward exponent is determined by a rectangular matrix multiplication exponent and the number of independent score differences left unstored. Storing a subquadratic number of scalars yields no polynomial savings over recomputing from scratch.

## Citation

```bibtex
@unpublished{jiang-gao-memory-recomputation-attention,
  title  = {Memory--Recomputation Tradeoffs for Exact Attention Backpropagation},
  author = {Jiang, Tao and Gao, Minbo},
  note   = {Preprint}
}
```
