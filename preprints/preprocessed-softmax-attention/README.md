# Preprocessed Softmax Attention Is as Hard as Matrix Multiplication

Tao Jiang and Minbo Gao

[Read the preprint (PDF)](./paper.pdf)

<!-- lean:preprocessed-softmax-attention -->
[Lean formalization (.zip)](https://github.com/jiangxioabai/matrix-multiplication-complexity/releases/download/lean-v1.0.0/preprocessed-softmax-attention-lean.zip) · [Lean source](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/MatrixComplexityLean/ResultsPreprocessedAttention.lean) · [Grade B coverage](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/coverage.md#preprocessed-softmax-attention)

The generic lower bounds use Wilkie’s theorem on the real exponential field.
<!-- /lean -->

## Main result

We study exact softmax attention for a batch of queries against a fixed key–value cache. In the exact real-arithmetic circuit model with exponential and logarithm gates, we prove a matrix-multiplication lower bound for almost every key matrix and every nonconstant value vector, even after arbitrary preprocessing of the cache.

## Citation

```bibtex
@unpublished{jiang-gao-preprocessed-softmax-attention,
  title  = {Preprocessed Softmax Attention Is as Hard as Matrix Multiplication},
  author = {Jiang, Tao and Gao, Minbo},
  note   = {Preprint}
}
```
