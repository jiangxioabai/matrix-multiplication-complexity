# Earlier supporting results

> Historical inventory at [ee7dca7](https://github.com/jiangxioabai/matrix-multiplication-complexity/tree/ee7dca7872f016bb8bc4d5d9a8913ebc3d9d4f95/formalization). The scope and open obligations below describe that earlier version. See [current coverage](./coverage.md) for all 14 papers.

The 13 papers listed here each have at least one verified supporting lemma in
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
[`MatrixComplexityLean/ArithmeticCircuitOpenDomain.lean`](./MatrixComplexityLean/ArithmeticCircuitOpenDomain.lean)
derives that symbolic correctness over the reals from correct pointwise
evaluation with nonzero denominators on a nonempty open set.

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

[`coefficientTensorPower_rankAtMost_of_mem_closure`](./MatrixComplexityLean/CoefficientBorderTensorProducts.lean)
proves that every `d`-fold power of a real coefficient tensor of border
rank at most `r` has an exact decomposition with at most `(d+1)^D * r^d`
terms, where `D` is the tensor's original number of coefficients. The
proof uses the closed span of monomials indexed by coordinate multiplicities.
[`DeltaRule.rectangularRankExponent_powerLowerBound`](./MatrixComplexityLean/RectangularRankPowerLimit.lean)
absorbs the polynomial overhead in the power level. If the exact rank at
every powered shape has a polynomial factor times `r^d`, then the base
outer side `s` satisfies `s^ω ≤ r` for the corresponding rectangular
rank exponent.
[`rectangularRankExponent_le_realCoefficientBorderRank`](./MatrixComplexityLean/VerificationRealBorderExponent.lean)
proves Proposition 4.2 in the exact rank exponent convention. It reindexes
the tensor powers as ordinary matrix products and applies the power bound
directly to the real coefficient closure. The same module gives the
integer ceiling on the nonlinear gate count from a factor-six rank certificate.

[`MatrixComplexityLean/CoefficientRankIndex.lean`](./MatrixComplexityLean/CoefficientRankIndex.lean)
reindexes a finite rank decomposition and pads it with zero terms to the
specified rank bound. The optional [OpenAI Lean adapter](./upstream/RealBorderBridge.lean)
uses this result to pass from real coefficientwise border rank to the
upstream complex geometric border rank, including for the rectangular
matrix-product tensor with its coordinate order made explicit.

[`MatrixComplexityLean/AsymptoticCosts.lean`](./MatrixComplexityLean/AsymptoticCosts.lean)
proves that eventual upper exponent bounds extend to every positive input size.
It transfers matching upper and lower exponents across two cost reductions when
the forward overhead exponent is at most the target exponent and the reverse
overhead exponent is strictly smaller.
[`AsymptoticGrowth.lean`](./MatrixComplexityLean/AsymptoticGrowth.lean)
absorbs fixed multiplicative constants into any positive exponent slack.
Matching lower and upper exponent bounds then yield a checked expression
`N^(γ + o(1))` for the eventual cost.

[`MatrixComplexityLean/TensorRank.lean`](./MatrixComplexityLean/TensorRank.lean)
defines a coefficient flattening and proves that its matrix rank is bounded by
the number of rank-one terms. For matrix multiplication, a selected flattening
minor is an identity matrix. Its determinant gives exact tensor rank at least
`m * n` and, by continuity, topological border rank at least `m * n` when
`p > 0` over a Hausdorff topological field. The papers' asymptotic border-rank
bounds require additional arguments.

[`MatrixComplexityLean/CircuitLowerBounds.lean`](./MatrixComplexityLean/CircuitLowerBounds.lean)
combines the circuit rank bounds with the flattening. The arithmetic gate
count of a correct division-free circuit, or the multiplication and division
count of a regular, symbolically correct circuit, is at least half the
dimension of the left input when there is at least one output column.

The upstream OpenAI Lean development proves the exact square and rectangular
matrix multiplication exponents for formally correct division-free programs
over every field. It also proves rank bounds that can be applied to the
paper-specific reductions once their tensor models are connected. The adapter
connects the border-rank definitions. Deriving the papers' exponent statements
from the upstream cost and rank theorems remains a separate proof obligation.
The pinned revision and adapter verification command are in [`upstream.md`](./upstream.md).

## Paper results

| Paper | Lean theorem | Verified result |
| --- | --- | --- |
| Exact Polynomial Attention | [`ExactPolynomialAttention.exists_kernel_change_weights`](./MatrixComplexityLean/KernelInterpolation.lean), [`ExactPolynomialAttention.selectorReadout_productPairing`](./MatrixComplexityLean/PolynomialAttentionReduction.lean) | A value derivative recovers the numerator and denominator when the anchor weight and denominator are nonzero. Interpolation replaces the kernel with a fixed linear combination of scaled readouts. Set-indicator labels and a kernel of degree at most `k+2` yield the mixed derivative pairing of independent matrix products. Circuit simulation and the asymptotic sum inequality remain proof obligations. |
| Strassen and Tensor Attention | `TensorAttention.tensor_contraction_reorder` | A finite three-way tensor contraction is preserved when the sums are regrouped. |
| Attention Precision | `AttentionPrecision.softmaxWeight_add_const` | A common score offset leaves softmax weights unchanged. |
| Preprocessed Softmax Attention | `PreprocessedAttention.normalizedValue_const` | A normalized weighted readout preserves constant value vectors. |
| Transformer Cache Updates | `TransformerCacheUpdates.causalReadout_prefix_invariant` | A causal readout is unchanged by score and value changes after `t`. |
| Attention Backpropagation | `MemoryRecomputationAttention.linear_storage_has_kernel` | A linear map into fewer scalar coordinates has a nonzero kernel direction. |
| Attention I/O | `AttentionIO.phase_count_lower_bound` | If each of `T` phases accesses at most `S` entries from each input matrix, covering all `mnp` scalar products requires `mnp ≤ T·S²` phase capacity. |
| Batched Top-1 Prediction | [`BatchedTop1.product_eq_iff_two_padded_anchor_tests`](./MatrixComplexityLean/BatchedTop1Verification.lean) | With padded features, rows, and candidates, checking whether the anchor wins in each active row of both signed batches is equivalent to `AB = Z`. The translated-orthant circuit lower bound and the cost of implementing the reductions remain proof obligations. |
| Softmax Sampling | `SoftmaxSampling.minEntropy_expectedTrials_eq_rpow`, [`SoftmaxSampling.taggedLaw_highTag_event_difference`](./MatrixComplexityLean/SoftmaxTaggedReplication.lean) | Rejection sampling has the exact target law and uses `n^(1−α)` expected proposals under the min-entropy cap. Tagged replication preserves the marginal law and gives a high-tag event of mass `4/5` versus `1/2` under the uniform law. The finite OV reduction and conditional complexity lower bound remain proof obligations. |
| Ridge Prediction | [`RidgePrediction.rectangularRidgeDesignFin_gram`](./MatrixComplexityLean/RidgeRectangularGram.lean), [`RidgePrediction.rectangularRidgeDesignFin_prediction`](./MatrixComplexityLean/RidgeRectangularPrediction.lean) | The padded complex design has the specified query and response coordinates. Its regularized Gram matrix has off-diagonal blocks `Z - U * V` and its transpose, and an identity on the unused columns. When `Z - U * V` is invertible, the selected prediction equals the corresponding entry of its inverse times `i`. The pole and arithmetic complexity arguments remain proof obligations. |
| Matrix Product Verification | [`ArithmeticDecisionTree.exists_frozen_arithmetic_path`](./MatrixComplexityLean/VerificationArithmeticPaths.lean), [`Program.fderiv_equalityPotential_apply`](./MatrixComplexityLean/VerificationReverseGradient.lean), [`MatrixProductVerification.uniform_limit_of_tilted_minima`](./MatrixComplexityLean/VerificationTiltLimit.lean) | A finite exact arithmetic decision tree yields a regular accepting path whose comparison residuals characterize the product graph in a compact output neighborhood. The path retains the tree's nonlinear and comparison cost bounds. The compiled reverse circuit gives the actual Fréchet derivative of the residual potential. Smooth strip selection remains a proof obligation. |
| Batched Delta-Rule Readouts | [`DeltaRule.finBDR_rectangularExponent_gate_lowerBound`](./MatrixComplexityLean/DeltaCanonicalIndex.lean), [`DeltaRule.finBatchedDeltaWork_lowerBound`](./MatrixComplexityLean/DeltaCanonicalLowerExponent.lean) | Correctness on the fixed-gate, fixed-norm domain gives the finite bound `h * (s^ω - 1) ≤ 2 * nonlinearCount` in the original `Fin` indices. With `N` time steps and state dimensions and `N^(b+o(1))` channels, Theorem 3.1(ii) gives the lower work exponent `1-b+ω(1,b,b)`. The matching work and depth upper bound remains a proof obligation. |
| Per-Example Gradient Clipping | `PerExampleGradientClipping.norm_clipVector_le` | Norm clipping never returns a vector longer than its threshold. |

[`DeltaRule.exists_rectangularDecomposition_of_batchedCoefficientPowers`](./MatrixComplexityLean/DeltaRankGrowth.lean)
extends the powered shape bound to every `N > 1`. Under `s > 1`, `q > 0`,
`α ≥ 0` and `s^α ≤ p`, the resulting exact decomposition of shape
`(N, ceil(N^α), N)` has at most `r * N^(log q / log s)` terms.
[`DeltaRule.mixedReadout_amortizedLowerBound_of_powerBounds`](./MatrixComplexityLean/DeltaBlockRankConnection.lean)
evaluates the actual readout's shared factors on matrix units to supply the
coefficient decomposition. A single-product rank lower bound of
`base^(k + 1)` at every powered shape then gives the shared term lower bound
`h * (base - 1)`.
[`DeltaRule.exists_rectangularDecomposition_of_restrictedReadouts`](./MatrixComplexityLean/DeltaProgramReadouts.lean)
derives one common bank of linear factors from the actual scalar program
on the two-parameter normalized key curves. It gives an exact rectangular
decomposition at every larger outer size from the program's finite
nonlinear gate budget. Its hypotheses include regularity at the base point
and correctness on those curves.
[`DeltaRule.computesActiveBDROn_satisfies_restriction`](./MatrixComplexityLean/DeltaActiveStreaming.lean)
proves that correctness on the active fixed-norm, fixed-gate domain suffices
for those hypotheses. The proof starts from the zero state and uses the
ordinary Delta update at every active token.
[`DeltaRule.poweredOuterRankExponent_eq`](./MatrixComplexityLean/DeltaExactRankExponent.lean)
changes the size parameter from weights `(1, 1/b, 1)` to `(b, 1, b)`,
including the effects of the ceilings in both directions.
[`DeltaRule.computesActiveBDROn_of_computesAmbientBDROn`](./MatrixComplexityLean/DeltaAmbientRestriction.lean)
shows that padding preserves the fixed-norm, fixed-gate domain and all
active prefix readouts. The circuit restriction uses
[`Program.substituteInputs`](./MatrixComplexityLean/DeltaInputSubstitution.lean)
to substitute constants or active input coordinates while preserving the
nonlinear gate count and regularity.
[`DeltaRule.restrictionSizes_fit`](./MatrixComplexityLean/DeltaRestrictionSizes.lean)
checks the paper's rounded time, state, and channel budgets. The same
module proves lower exponents `b` for the active side and `1-b` for the
number of complete rounds, and shows that any fixed inner exponent
strictly below `1/b` fits. Its finite-to-asymptotic transfer absorbs the
one lost rank term per round.
[`DeltaRule.enlargeInnerCoefficients`](./MatrixComplexityLean/DeltaInnerBlocking.lean)
multiplies an exact coefficient decomposition by the rank of a length-`q`
inner product. This allows up to `q` times the original inner dimension
with unchanged outer dimensions and at most `q` times the rank budget.
The same module gives the entrywise decomposition for every shape.
[`DeltaRule.rectangularRankExponent_add_inner`](./MatrixComplexityLean/DeltaExponentMonotonicity.lean)
shows that increasing the inner size exponent by `δ` increases the
rank exponent by at most `δ`. The module proves the input and output
flattening lower bounds on this exponent and checks that taking the
infimum of exact power bounds agrees with the definition using positive
exponent slack.
[`DeltaRule.poweredOuterRankExponent_eq_longFirst`](./MatrixComplexityLean/DeltaRankSymmetry.lean)
identifies the exponent at weights `(b,1,b)` with the exponent at the
paper's weights `(1,b,b)`. The proof rotates the three finite coefficient
factors without changing the number of rank terms.
[`DeltaRule.batchedDeltaWork_lowerBound`](./MatrixComplexityLean/DeltaLowerExponent.lean)
combines the finite bound, exact rounding, and inner-exponent continuity
to establish the asymptotic lower exponent of Theorem 3.1(ii) for the
structured ambient recurrence. The lower bound holds independently of
circuit depth.
[`SumTree.compileFin_bounds`](./MatrixComplexityLean/ArithmeticCircuitDepth.lean)
checks an actual balanced summation program. Its additional depth is at
most `Nat.clog 2 n` for a sum of `n` terms, counting scalar arithmetic gates
along dependency paths.
[`Code.inlineProgram_depth_le_of_reads`](./MatrixComplexityLean/ArithmeticCircuitInlining.lean)
checks circuit composition with shared registers. The work is additive,
and the depth of the added computation is controlled by the ports it reads.
[`compileForm_spec`](./MatrixComplexityLean/ArithmeticCircuitLinearForms.lean)
checks the value, work and depth of an actual weighted sum program. The
same module compiles families of these forms with shared input wires.
[`Program.standardRegularAt_of_divisionFree`](./MatrixComplexityLean/ArithmeticCircuitDivisionFree.lean)
proves that the compiled division-free programs are regular on all real
inputs. Inlining and the linear form compiler preserve that gate class.
[`Program.exists_arithmeticProgram`](./MatrixComplexityLean/DivisionFreeProgramConversion.lean)
converts a division-free scalar program into the bilinear algorithms
circuit representation while preserving all selected output values and
its arithmetic work bound.
[`DeltaRule.rectangularBlock_mul_eq_rankProducts`](./MatrixComplexityLean/DeltaRankBlockProducts.lean)
proves that a rank decomposition computes each output block by
recombining the smaller products. This is the block identity used in
the recursive multiplication program.
[`DeltaRule.rankProductAtDepth_correct`](./MatrixComplexityLean/DeltaRecursiveRankProduct.lean)
iterates the block identity at every tensor-power depth, including the
scalar base case.
[`DeltaRule.Chunk.residualMatrix_mul_residuals`](./MatrixComplexityLean/DeltaChunkEquations.lean)
identifies the unit lower triangular system for the residuals. The same
module proves the masked output product and the outgoing state formula.
[`DeltaRule.Chunk.residuals_eq_inverse`](./MatrixComplexityLean/DeltaChunkInverse.lean)
solves the residual system using its determinant-one inverse and checks
the two-sided block inverse identity used in the recursive construction.
[`DeltaRule.powerTwoLowerInverse_spec`](./MatrixComplexityLean/DeltaBlockTriangularInverse.lean)
proves recursive inversion by splitting both diagonal blocks, with scalar
base case `1`. [`DeltaRule.paddedLowerInverse_spec`](./MatrixComplexityLean/DeltaChunkPadding.lean)
extends the construction to arbitrary widths by adjoining an identity
block and taking the leading submatrix of the inverse.
[`DeltaRule.Chunk.evaluateSchedule_correct`](./MatrixComplexityLean/DeltaChunkSchedule.lean)
identifies each scheduled boundary state with the corresponding prefix of
the recurrence over individual tokens. The same module checks every
scheduled readout, coverage of all token indices for positive widths, and
the terminal state after the last chunk, including a short final chunk.
[`DeltaRule.chunkProductRankAtMost`](./MatrixComplexityLean/DeltaChunkShapes.lean)
checks that every product shape in the chunk fits the common rectangular
rank budget for `(m, d, m)`, using a cyclic rotation for the outgoing state.
[`DeltaRule.batchedDeltaWork_admissible_of_chunkBound`](./MatrixComplexityLean/DeltaUpperCosts.lean)
proves that the proposed finite chunk costs and quadratic overhead give the
matching upper work exponent. The module also solves the work and depth
recurrences for rank blocks and triangular inversion. Constructing the
division-free circuit that realizes those finite recurrences remains a
proof obligation.
[`DeltaRule.scheduledDepth_le`](./MatrixComplexityLean/DeltaScheduleDepth.lean)
charges the preprocessing depth once on each path through the schedule.
The same module converts a quadratic-logarithmic preprocessing cost and
logarithmic depth per state transition to the rounded depth bound in
Theorem 4.3.
[`DeltaRule.minimumDeltaWork_growth_of_upper_circuits`](./MatrixComplexityLean/DeltaOptimalWork.lean)
relates the minimum in the paper's all-real arithmetic model to the
canonical finite lower bound. It derives the matching growth statement
from circuits attaining the upper work exponent with arbitrary positive
slack. The construction of that family is a separate proof obligation.

For matrix product verification, [`exists_open_uniform_signed_gap`](./MatrixComplexityLean/VerificationGapSelection.lean)
uses the Baire property to make a pointwise eventual signed gap uniform on
a nonempty open set. This step requires continuous gap functions in the base
variables and pointwise eventual sign choices. The tail version only
requires continuity for tilt values in the chosen positive-side tails.
[`mem_rankClosure_of_selected_mixed_derivatives`](./MatrixComplexityLean/VerificationBorderLimit.lean)
proves that fixed signed-gap rectangles force the coefficientwise border
rank bound for a bilinear limit of selected maps with bounded mixed rank.
It uses two mean value arguments on each rectangle and exact mixed
differentiation of the bilinear target. Its hypotheses include existence of
the signed-gap rectangles and pointwise convergence at their corners.
[`nonempty_signedGapRectangle_of_stabilization`](./MatrixComplexityLean/VerificationSignedRectangle.lean)
obtains such a closed rectangle at a fixed tilt direction from continuity,
pointwise eventual signed gaps, and local rectangle regularity.
[`coordinateSlice_derivatives_of_contDiffAt_two`](./MatrixComplexityLean/VerificationSmoothRectangles.lean)
derives the rectangle regularity and differentiability hypotheses directly
from local `C²` regularity of the selected map along the two varying input
coordinates.
[`nonempty_signedGapRectangle_of_finite_interval_fibers`](./MatrixComplexityLean/VerificationIntervalGapRectangle.lean)
derives pointwise stabilization when every signed-gap fiber is a finite
union of intervals or points. This uses the one-variable interval lemma
in [`VerificationSignStabilization.lean`](./MatrixComplexityLean/VerificationSignStabilization.lean).
Establishing these finite decompositions for the selected verifier
minimizers remains a proof obligation.
[`exists_open_uniform_firstBand`](./MatrixComplexityLean/VerificationCylindricalStrip.lean)
extracts a uniform positive strip from a finite cylindrical decomposition
above an open base cell. The statement assumes the given sections and
bands are compatible with the zero-tilt boundary.
[`AcceptingTrace.uniform_limit_of_tilted_potential`](./MatrixComplexityLean/VerificationTiltedTrace.lean)
proves convergence of the tilted minimizers to the product graph uniformly on
compact input and tilt sets. The same module proves a uniform interior margin
when the product graph lies inside the output ball.
[`existsUnique_lex_minimizer`](./MatrixComplexityLean/VerificationLexMin.lean)
proves existence and uniqueness of the lexicographically least minimizer of a
continuous potential on a nonempty compact finite-dimensional fiber.
[`definable_lexMinimizerRelation`](./MatrixComplexityLean/VerificationDefinableSelection.lean)
proves definability of the corresponding relation from definable order,
feasibility and potential. Smoothness of the selection remains a proof obligation.
[`Program.definable_equalityPotential`](./MatrixComplexityLean/VerificationDefinableArithmetic.lean)
proves that the frozen circuit potential is definable from the definable
arithmetic primitives. The exponential model uses definability of `exp` and
the fact that `log` on the positive reals is its inverse.
[`exists_definable_lex_minimizer`](./MatrixComplexityLean/VerificationDefinableMinimizers.lean)
constructs the lexicographic selection as a function and proves definability
of its graph on the parameter domain. The same module checks definability
of the linear tilt of the circuit potential.
[`definable_coordinateDeriv`](./MatrixComplexityLean/VerificationDefinableDerivative.lean)
expresses coordinate differentiation by a first-order limit formula.
The resulting function agrees with the coordinate derivative wherever that
derivative exists. Constructing a strip of differentiability remains a
separate proof obligation.
[`claimGradient_eq_smul_of_tilted_minimum`](./MatrixComplexityLean/VerificationStationaryGradient.lean)
identifies the reverse program's claim-coordinate output with `t • v` at
every interior minimum of the tilted potential on the regular domain.
[`coefficientRankAtMost_smooth_selection_hessian`](./MatrixComplexityLean/VerificationTiltedRank.lean)
proves the mixed rank bound for a smooth stationary selection at a nonzero
tilt scale. Varying the tilt direction makes the output derivative block
invertible, so applying its inverse preserves the bound `6 * nonlinearCount`.
The module also proves continuity of the mixed coefficient map within a
`C²` selection region.
[`coefficientRankAtMost_tiltedMinimizer_hessian`](./MatrixComplexityLean/VerificationTiltedMinimizerRank.lean)
combines stationarity and invertibility for the selected interior minimum
itself. Its hypotheses are local minimality and regularity, `C²` dependence
on the input, and differentiability with respect to the full tilt vector.
[`Tape.dot_reverse_seed`](./MatrixComplexityLean/VerificationReverseChain.lean)
proves the seeded reverse chain rule on a scalar tape. Repeated loads and
shared parents retain every adjoint contribution.
[`Source.compileReverse_values`](./MatrixComplexityLean/VerificationReverseCompiler.lean)
proves that a generated scalar program computes the seeded reverse tape.
It stays regular on the original program's regular domain and uses at most
three times its nonlinear gate count. The general compiler counts one
additional accumulation per input load.
[`Source.compileWiredReverse_spec`](./MatrixComplexityLean/VerificationReverseInputWiring.lean)
checks the reverse program that reuses the existing adjoint wire when each
input is loaded at most once. Its arithmetic cost is at most five times the
original cost plus three gates per equality test.
[`Source.exists_exactReverse`](./MatrixComplexityLean/VerificationInputNormalization.lean)
extends that bound to arbitrary programs by reusing the input registers
and remapping the equality test operands. It preserves their values and
directional derivatives, so it also preserves the original reverse output.
[`coefficientRankAtMost_equalityGradient_mixedDerivative`](./MatrixComplexityLean/VerificationReverseGradient.lean)
combines the analytic derivative identity with the generated reverse
program. The mixed derivative tensor for any selected gradient output
coordinates has rank at most six times the path's nonlinear gate count.
[`gradientDerivative_bijective_of_stationary_selection`](./MatrixComplexityLean/VerificationTiltDerivatives.lean)
proves invertibility of the output derivative for a differentiable stationary
selection at nonzero tilt scale. The same module differentiates stationarity
twice to relate the mixed derivative of the selected graph to the gradient
Hessian.
[`coefficientRankAtMost_mixedDerivative_of_standardRegularAt`](./MatrixComplexityLean/VerificationAnalyticRank.lean)
proves a mixed-derivative coefficient rank bound of twice the nonlinear
gate count for a real straight-line program. The proof includes multiplication,
division, exponential, and logarithm gates on their regular domains. It
also identifies the mixed-slice derivative with the iterated Fréchet derivative.
[`Program.isOpen_standardRegularAt`](./MatrixComplexityLean/VerificationGateRegularity.lean)
proves that nonzero division denominators and positive logarithm inputs
persist in a neighborhood at every regular point. The same module proves
smoothness of every register on that domain.
[`exists_single_comparison_verifier`](./MatrixComplexityLean/VerificationUpperBound.lean)
compiles any correct division-free matrix product program into a verifier
with one comparison and `3 * m * p` extra arithmetic gates for an `m × p`
claimed output. The same module rules out continuous exact Boolean verification
along a claim line through a correct output and a nonzero incorrect output.
[`exists_arithmeticDecisionTree_verifier`](./MatrixComplexityLean/VerificationTreeUpperBound.lean)
translates the one-comparison verifier into the same arithmetic decision
tree model as the frozen-path lower bound. It counts exactly one comparison
and `3 * m * p` additional arithmetic gates.
[`verification_growth_of_finite_bounds`](./MatrixComplexityLean/VerificationAsymptotic.lean)
absorbs the quadratic overhead and the factor-six lower-bound constant
into the claimed verification exponent. The same module derives the
integer ceiling on the gate count from the finite rank inequalities.
Those inequalities and admissibility of the multiplication exponent are
explicit hypotheses.

## Main theorem targets

| Main result to verify | Source |
| --- | --- |
| Polynomial attention quadratic exponent, degree-dependent lower bound, and matching evaluation bounds where stated | [Theorems 4.1, 5.3 and 6.1 and Corollary 6.3](../preprints/exact-polynomial-attention/paper.pdf) |
| Strassen attention square exponent and tensor attention circuit bounds | [Theorems 3.1, 3.2, 4.5 and 5.1 and Corollary 3.3](../preprints/strassen-and-tensor-attention/paper.pdf) |
| Approximate attention precision regimes and finite border-size bound | [Theorems 3.1–3.3, 4.1 and 4.2](../preprints/arbitrarily-accurate-softmax-attention/paper.pdf) |
| Generic-key preprocessed attention lower bound and online variants | [Theorems 2.2, 6.1 and 6.2](../preprints/preprocessed-softmax-attention/paper.pdf) |
| Transformer cache update reduction and update exponents | [Theorems 1.1 and 1.2](../preprints/exact-transformer-cache-updates/paper.pdf) |
| Attention backpropagation memory–recomputation exponent | [Theorem 2.2](../preprints/memory-recomputation-attention/paper.pdf) |
| Square and rectangular I/O bounds for attention and matrix multiplication | [Theorems 2.4–2.6](../preprints/unrestricted-attention-io/paper.pdf) |
| Batched Top-1 circuit lower bounds, width dependence, and comparison count | [Theorems 4.1, 5.1 and 5.3](../preprints/exact-batched-top1/paper.pdf) |
| Min-entropy sampling upper bound and conditional lower bound | [Theorem 2.2](../preprints/softmax-sampling-min-entropy/paper.pdf) |
| Ridge prediction exponent and equivalences at square width | [Theorem 6.2 and Corollary 6.5](../preprints/exact-ridge-prediction/paper.pdf) |
| Deterministic verification border-rank bound and arithmetic exponent | [Theorems 3.1 and 4.1](../preprints/deterministic-matrix-product-verification/paper.pdf) |
| Batched Delta Rule work bound and depth tradeoff | [Theorem 3.1](../preprints/delta-rule-work-depth/paper.pdf) |
| Per-example gradient clipping work exponents and reduction for the lower bound | [Theorems 3.1 and 4.6](../preprints/exact-per-example-gradient-clipping/paper.pdf) |

The simulation of analytic gates, the paper-specific definable-selection
arguments, and most exponent arguments remain proof obligations.
