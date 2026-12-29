# The Arithmetic Complexity of Exact Polynomial Attention

Tao Jiang and Minbo Gao (equal contribution)

[Read the preprint (PDF)](./paper.pdf)

<!-- lean:exact-polynomial-attention -->
[Lean formalization (.zip)](https://github.com/jiangxioabai/matrix-multiplication-complexity/releases/download/lean-v1.0.0/exact-polynomial-attention-lean.zip) · [Lean source](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/MatrixComplexityLean/ResultsPolynomialAttention.lean) · [Grade A coverage](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/coverage.md#exact-polynomial-attention)

The numerical exponents and gap thresholds retain Hypothesis 2.3 from the paper.
<!-- /lean -->

## Main result

We study normalized polynomial attention in extended arithmetic circuits. For every fixed even degree, we reduce exact evaluation to the algebraic complexity of the unnormalized numerator with constant overhead. With N queries and keys of width N^a, the exact quadratic-attention exponent is ω(1, a, a), the exponent for multiplying an N × N^a matrix by an N^a × N^a matrix. At higher even degrees, polynomial selectors embed a direct sum of rectangular matrix products into one attention computation, yielding degree-dependent lower bounds.

## Citation

```bibtex
@unpublished{jiang-gao-exact-polynomial-attention,
  title  = {The Arithmetic Complexity of Exact Polynomial Attention},
  author = {Jiang, Tao and Gao, Minbo},
  note   = {Preprint}
}
```
