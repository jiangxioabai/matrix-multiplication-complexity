import MatrixComplexityLean.HigherSeparation
import MatrixComplexityLean.HigherGraphRate
import MatrixComplexityLean.HigherLastMerge
import MatrixComplexityLean.HigherReduction
import MatrixComplexityLean.HigherPowerCeiling
import MatrixComplexityLean.HigherLift

/-!
# Strassen Attention Lower Bounds and Faster Tensor Attention

The top-level statements are in MatrixComplexity.TensorAttention and
its nested namespaces Nonscalar, Mixed and Flatten. The uniform local
bounds quantify over unrestricted programs on open domains. Upper
bounds construct globally regular programs. Hypothesis21 and
WeightedGraph4 appear only in the conditional results.

The real and complex logarithmic differential arguments are proved in
the LogForms modules. The coverage table identifies the external inputs
on graded operators and integer partitions.
-/
