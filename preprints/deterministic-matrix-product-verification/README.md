# Deterministic Verification of Real Matrix Products Is as Hard as Multiplication

Tao Jiang and Minbo Gao (co-first authors, equal contribution)

[Read the preprint (PDF)](./paper.pdf)

<!-- lean:deterministic-matrix-product-verification -->
[Lean formalization (.zip)](https://github.com/jiangxioabai/matrix-multiplication-complexity/releases/download/lean-v1.0.0/deterministic-matrix-product-verification-lean.zip) · [Lean source](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/MatrixComplexityLean/ResultsDeterministicVerification.lean) · [Grade B coverage](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/coverage.md#deterministic-matrix-product-verification)

The accepting-path argument uses Wilkie’s theorem on the real exponential field.
<!-- /lean -->

## Main result

Can a deterministic algorithm verify a claimed real matrix product faster than it can compute the product? In the algebraic computation tree model, the paper shows that verification has the same arithmetic exponent as multiplication, including for rectangular products. The lower bound comes from a general theorem for bilinear maps that bounds the number of nonlinear gates on an accepting path in terms of border rank. The verification bound also applies when exponential and logarithm gates are allowed.

## Citation

```bibtex
@unpublished{jiang-gao-deterministic-matrix-product-verification,
  title  = {Deterministic Verification of Real Matrix Products Is as Hard as Multiplication},
  author = {Jiang, Tao and Gao, Minbo},
  note   = {Preprint}
}
```
