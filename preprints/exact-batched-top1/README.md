# Exact Batched Top-1 Prediction Is as Hard as Matrix Multiplication

Tao Jiang and Minbo Gao (co-first authors, equal contribution)

[Read the preprint (PDF)](./paper.pdf)

<!-- lean:exact-batched-top1 -->
[Lean formalization (.zip)](https://github.com/jiangxioabai/matrix-multiplication-complexity/releases/download/lean-v1.0.0/exact-batched-top1-lean.zip) · [Lean source](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/MatrixComplexityLean/ResultsBatchedTop1.lean) · [Grade B coverage](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/coverage.md#exact-batched-top1)

The proofs use Wilkie’s theorem, Alon’s sign bound, AKS sorting and fast circuits for polynomial products, power sums, binary convolution and Hankel determinants.
<!-- /lean -->

## Main result

Given a batch of queries and candidate vectors, exact Top-1 prediction returns a maximizing inner-product index for each query. At square width, the paper shows that this task has the same arithmetic exponent as matrix multiplication in the deterministic real arithmetic model with exact comparisons. Its lower bound extracts a border-rank decomposition from the sign tests on an accepting path. The paper also extends the lower bound to Top-$k$ outputs and gives upper and lower bounds at rectangular widths.

## Citation

```bibtex
@unpublished{jiang-gao-exact-batched-top1,
  title  = {Exact Batched {Top-1} Prediction Is as Hard as Matrix Multiplication},
  author = {Jiang, Tao and Gao, Minbo},
  note   = {Preprint}
}
```
