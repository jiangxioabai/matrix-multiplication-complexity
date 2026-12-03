# Coverage

Each of the website's 13 papers has at least one verified supporting lemma in
[`MatrixComplexityLean/Papers.lean`](./MatrixComplexityLean/Papers.lean) or the
modules linked below.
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

[`MatrixComplexityLean/ArithmeticCircuitDivision.lean`](./MatrixComplexityLean/ArithmeticCircuitDivision.lean)
proves the corresponding rank bound with division. It counts each
multiplication or division gate once and assumes a regular base point and
symbolic correctness after clearing denominators in two scaling variables.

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

[`MatrixComplexityLean/AsymptoticCosts.lean`](./MatrixComplexityLean/AsymptoticCosts.lean)
proves that eventual upper exponent bounds extend to every positive input size.
It transfers matching upper and lower exponents across two cost reductions when
the forward overhead exponent is at most the target exponent and the reverse
overhead exponent is strictly smaller.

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
| Exact Polynomial Attention | [`ExactPolynomialAttention.exists_kernel_change_weights`](./MatrixComplexityLean/KernelInterpolation.lean), [`ExactPolynomialAttention.selectorReadout_productPairing`](./MatrixComplexityLean/PolynomialAttentionReduction.lean) | A value derivative recovers the numerator and denominator when the anchor weight and denominator are nonzero. Interpolation replaces the kernel with a fixed linear combination of scaled readouts. Set-indicator labels and a kernel of degree at most `k+2` yield the mixed derivative pairing of independent matrix products. Circuit simulation and the asymptotic sum inequality remain proof obligations. |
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
| Batched Delta-Rule Readouts | [`DeltaRule.recover_independent_products`](./MatrixComplexityLean/DeltaRuleReduction.lean), [`DeltaRule.normalizedKeyTransition_first_order_expansion`](./MatrixComplexityLean/DeltaNormalizedKeys.lean) | Linear source reparameterization and consecutive mixed readout differences recover the independent products in the restricted recurrence. The normalized keys have fixed norm and an explicit quadratic remainder after the linear transition term. The analytic composition of these steps, circuit overhead, and the asymptotic bound remain proof obligations. |
| Per-Example Gradient Clipping | `PerExampleGradientClipping.norm_clipVector_le` | Norm clipping never returns a vector longer than its threshold. |

The passage from open-domain correctness to symbolic correctness, the
simulation of analytic gates, the paper-specific definable-selection
arguments, and most exponent arguments remain proof obligations.
