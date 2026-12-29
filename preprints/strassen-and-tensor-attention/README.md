# Matrix Multiplication Lower Bounds for Strassen Attention and a Faster Algorithm for Tensor Attention

Tao Jiang and Minbo Gao (co-first authors, equal contribution)

[Read the preprint (PDF)](./paper.pdf)

<!-- lean:strassen-and-tensor-attention -->
[Lean formalization (.zip)](https://github.com/jiangxioabai/matrix-multiplication-complexity/releases/download/lean-v1.0.0/strassen-and-tensor-attention-lean.zip) · [Lean source](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/MatrixComplexityLean/ResultsStrassenTensor.lean) · [Grade B coverage](https://github.com/jiangxioabai/matrix-multiplication-complexity/blob/ab9213c033cf9ce90384a3acd1f84c1901755047/formalization/coverage.md#strassen-and-tensor-attention)

The tensor upper bounds use the graded operator identity with normalized duality and the Hardy–Ramanujan partition asymptotic.
<!-- /lean -->

## Main result

For exact normalized Strassen attention, the paper proves a matrix multiplication lower bound in extended arithmetic circuits, even at width one. The bound matches the known algorithm at the exponent level. For tensor attention, a rational crossing identity gives a faster algorithm based on four rectangular matrix products. Its stated numerical exponents depend on the claimed closed form for rectangular matrix multiplication exponents, and the optimal exponent over the full width range remains open.

## Citation

~~~bibtex
@unpublished{jiang-gao-strassen-and-tensor-attention,
  title  = {Matrix Multiplication Lower Bounds for {Strassen} Attention and a Faster Algorithm for Tensor Attention},
  author = {Jiang, Tao and Gao, Minbo},
  note   = {Preprint}
}
~~~
