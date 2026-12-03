# Coverage

Each of the website's 13 papers has one verified core lemma in
[`MatrixComplexityLean/Papers.lean`](./MatrixComplexityLean/Papers.lean).
These are supporting results; the papers' full asymptotic complexity theorems
are not claimed as formalized.

## Shared foundation

[`MatrixComplexityLean/BilinearAlgorithms.lean`](./MatrixComplexityLean/BilinearAlgorithms.lean)
defines finite rank-one decompositions of trilinear forms, the matrix-product
pairing, proves linearity in each input, and identifies the pairing with
`∑ i j, (A * B) i j * C i j`. The entrywise algorithm gives tensor rank at most
`m * p * n`. This verifies the bilinear algorithm model and its basic cubic
upper bound.

[`MatrixComplexityLean/ArithmeticCircuits.lean`](./MatrixComplexityLean/ArithmeticCircuits.lean)
models shared registers in a division-free arithmetic program. The bilinear
coefficient of each register lies in the linear span of one shared bank of
products, with at most two products per multiplication gate. A correct
matrix multiplication program over an infinite integral domain therefore
gives a tensor rank bound of twice its number of multiplication gates.

[`MatrixComplexityLean/BorderRank.lean`](./MatrixComplexityLean/BorderRank.lean)
defines border rank as membership in the topological closure of the rank-bounded
set and proves that exact rank bounds imply the corresponding closure bound.
It also proves that any continuous scalar invariant vanishing on the rank-`r`
set vanishes on its topological closure. The closure convention is topological;
this interface uses pointwise convergence of trilinear forms.

[`MatrixComplexityLean/AlgebraicBorderRank.lean`](./MatrixComplexityLean/AlgebraicBorderRank.lean)
transfers this closure bound to the finite coefficient tensor. Over the reals,
it then sends coefficientwise border rank to the complex Zariski rank bound
by testing polynomial vanishing on complex tensors and using continuity on
the real rank locus.

[`MatrixComplexityLean/TensorRank.lean`](./MatrixComplexityLean/TensorRank.lean)
defines a coefficient flattening and proves that its matrix rank is bounded by
the number of rank-one terms. For matrix multiplication, a selected flattening
minor is an identity matrix. Its determinant gives exact tensor rank at least
`m * n` and, by continuity, topological border rank at least `m * n` when
`p > 0` over a Hausdorff topological field. The papers' asymptotic border-rank
bounds require additional arguments.

The upstream OpenAI Lean development proves the exact square and rectangular
matrix multiplication exponents for formally correct division-free programs
over every field. It also proves rank bounds that can be applied to the
paper-specific reductions once their tensor models are connected. These
results are currently recorded as source references in
[`upstream.md`](./upstream.md).

| Paper | Lean theorem | Verified result |
| --- | --- | --- |
| Exact Polynomial Attention | [`PolynomialKernelFeatures.polynomial_attention_feature_factorization`](./MatrixComplexityLean/PolynomialKernelFeatures.lean) | Every degree-`d` dot-product kernel has an exact tensor-power feature map, and its weighted batch numerator is the contraction with weighted key features; degree two specializes to the weighted Gram-matrix factorization. |
| Strassen and Tensor Attention | `TensorAttention.tensor_contraction_reorder` | A finite three-way tensor contraction is preserved when the sums are regrouped. |
| Attention Precision | `AttentionPrecision.softmaxWeight_add_const` | A common score offset leaves softmax weights unchanged. |
| Preprocessed Softmax Attention | `PreprocessedAttention.normalizedValue_const` | A normalized weighted readout preserves constant value vectors. |
| Transformer Cache Updates | `TransformerCacheUpdates.causalReadout_prefix_invariant` | A causal readout is unchanged by score and value changes after `t`. |
| Attention Backpropagation | `MemoryRecomputationAttention.linear_storage_has_kernel` | A linear map into fewer scalar coordinates has a nonzero kernel direction. |
| Attention I/O | `AttentionIO.phase_count_lower_bound` | If each of `T` phases accesses at most `S` entries from each input matrix, covering all `mnp` scalar products requires `mnp ≤ T·S²` phase capacity. |
| Batched Top-1 Prediction | `BatchedTop1.batched_orthant_reduction` | Entrywise `AB ≤ Z` is equivalent to every anchor winning under least-index tie breaking. |
| Softmax Sampling | `SoftmaxSampling.minEntropy_expectedTrials_eq_rpow` | A uniform rejection proposal with a valid atom cap has the exact target law conditioned on acceptance; Mathlib's geometric measure formalizes repeated independent retries, giving expected proposal count `n^(1−α)` under the min-entropy cap `n^(-α)`. The conditional OV lower bound remains unformalized. |
| Ridge Prediction | `RidgePrediction.ridgeCoefficient_solves_normal_equation` | The one-feature ridge coefficient solves the regularized normal equation. |
| Matrix Product Verification | `MatrixProductVerification.matrixProduct_eq_iff_basis_checks` | Matrix equality is equivalent to agreement on every basis vector. |
| Batched Delta-Rule Readouts | [`DeltaRule.recover_independent_products`](./MatrixComplexityLean/DeltaRuleReduction.lean) | The restricted state recurrence tracks the four square-free coefficients. Linear source reparameterization and consecutive mixed readout differences recover the independent matrix products. Analytic key normalization, circuit overhead, and the asymptotic bound remain proof obligations. |
| Per-Example Gradient Clipping | `PerExampleGradientClipping.norm_clipVector_le` | Norm clipping never returns a vector longer than its threshold. |

The conversions for circuits with division and analytic gates, the
paper-specific definable-selection arguments, and most exponent arguments
remain proof obligations.
