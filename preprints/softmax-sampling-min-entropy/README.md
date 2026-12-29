# The Query Complexity of Softmax Sampling under a Min-Entropy Promise

Tao Jiang and Minbo Gao (co-first authors, equal contribution)

[Read the preprint (PDF)](./paper.pdf)

<!-- lean:softmax-sampling-min-entropy -->
[Lean formalization (.zip)](https://github.com/jiangxioabai/matrix-multiplication-complexity/releases/download/lean-v1.0.0/softmax-sampling-min-entropy-lean.zip) · [Lean source](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/MatrixComplexityLean/ResultsSoftmaxSampling.lean) · [Grade B coverage](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/coverage.md#softmax-sampling-min-entropy)

The lower bounds retain rOVC. The sampling lower bound also uses Chen’s Lemma 3.3 on the Boolean inner-product gap.
<!-- /lean -->

## Main result

For a fixed vocabulary matrix, a supplied probability cap under a min-entropy promise gives an exact softmax sampler with nearly $V^{1-\alpha}$ expected online work on a randomized word RAM. Under randomized Orthogonal Vectors, the sampling exponent is optimal even at any fixed total variation error below one, while greedy decoding on the same input class requires exponent one.

## Citation

```bibtex
@unpublished{jiang-gao-softmax-sampling-min-entropy,
  title  = {The Query Complexity of Softmax Sampling under a Min-Entropy Promise},
  author = {Jiang, Tao and Gao, Minbo},
  note   = {Preprint}
}
```
