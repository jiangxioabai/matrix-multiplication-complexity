# Exact Transformer Cache Updates Are as Hard as Matrix Multiplication

Tao Jiang and Minbo Gao (co-first authors, equal contribution)

[Read the preprint (PDF)](./paper.pdf) · [Full abstract](https://jiangxioabai.github.io/matrix-multiplication-complexity/preprints/exact-transformer-cache-updates/)

<!-- lean:exact-transformer-cache-updates -->
[Lean formalization (.zip)](https://github.com/jiangxioabai/matrix-multiplication-complexity/releases/download/lean-v1.0.0/exact-transformer-cache-updates-lean.zip) · [Lean source](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/MatrixComplexityLean/ResultsCacheUpdates.lean) · [Grade B coverage](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/coverage.md#exact-transformer-cache-updates)

The lifting argument uses Wilkie’s theorem on the real exponential field.
<!-- /lean -->

## Main result

At width proportional to sequence length, one edit can make a three-layer attention-only Transformer cache as costly to update exactly as to recompute.

## Citation

~~~bibtex
@unpublished{jiang-gao-exact-transformer-cache-updates,
  title  = {Exact {Transformer} Cache Updates Are as Hard as Matrix Multiplication},
  author = {Jiang, Tao and Gao, Minbo},
  year   = {2026},
  note   = {Preprint}
}
~~~
