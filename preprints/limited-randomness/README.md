# Verifying Matrix Products with Limited Randomness

Tao Jiang and Minbo Gao · Preprint, version 5 · December 17, 2026

[Read the preprint (PDF)](./paper.pdf) · [Abstract and figure](https://jiangxioabai.github.io/matrix-multiplication-complexity/preprints/limited-randomness/)

<!-- lean:limited-randomness -->
[Lean formalization (.zip)](https://github.com/jiangxioabai/matrix-multiplication-complexity/releases/download/lean-v1.0.0/limited-randomness-lean.zip) · [Lean source](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/MatrixComplexityLean/ResultsLimitedRandomness.lean) · [Grade B coverage](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/coverage.md#limited-randomness)

The proofs use coordinates for definable germs, the no-retraction theorem and dimension bounds. Some extensions also use complex analytic geometry or a positive dual exponent.
<!-- /lean -->

## Main result

For square real matrix products and $\kappa\log_2 n+o(\log n)$ fair bits at fixed positive soundness error and a constant acceptance gap, the optimal nonlinear gate exponent is $\omega(\alpha,1,\alpha)$ with $\alpha=\max\{0,1-\kappa/2\}$. The optimal total cost exponent is $\max\{2,\omega(\alpha,1,\alpha)\}$. Both exponents also hold for worst-input expected cost.

## Citation

```bibtex
@unpublished{jiang-gao-limited-randomness,
  title  = {Verifying Matrix Products with Limited Randomness},
  author = {Jiang, Tao and Gao, Minbo},
  year   = {2026},
  note   = {Preprint, version 5},
  url    = {https://jiangxioabai.github.io/matrix-multiplication-complexity/preprints/limited-randomness/}
}
```
