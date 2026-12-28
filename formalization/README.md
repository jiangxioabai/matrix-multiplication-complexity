# Lean proofs for the 14 papers

Start with the [coverage table](./coverage.md). Each section identifies a PDF by
SHA-256 and maps its main results to theorem statements, proof files, original
assumptions and external results. The [library root](./MatrixComplexityLean.lean)
imports all 14 entry modules. The scope is the principal results and the arguments
they require. Examples, alternative proofs and open questions are outside that scope
unless the table explicitly includes them.

- **A** means that Lean checks the result under the assumptions in the paper.
  A conditional lower bound still has its stated hypotheses.
- **B** means that Lean checks an implication from additional, named results in
  the literature. The corresponding arguments of the theorem are visible in its
  type. The coverage table records the version used and its application.
- **C** marks an outstanding proof or check and prevents a release.

The paper grade is the lowest grade among its rows. The axiom audit checks
the proof terms. To understand a result, also read the types of its explicit
parameters and the definitions of the predicates in the statement.

## Build

Run from this directory with Git and [Elan](https://github.com/leanprover/elan)
installed. The [toolchain](./lean-toolchain) fixes Lean 4.34.1.
The [manifest](./lake-manifest.json) pins Mathlib and its dependencies.

```sh
lake exe cache get
lake build
```

For one paper, use its entry module, for example
`lake build MatrixComplexityLean.ResultsSoftmaxSampling`. Each paper archive
also includes an `Audit.lean` file. Run `lake env lean Audit.lean` from the
extracted directory and compare the output with `audit.txt`. The audit uses
`#check`, `#print` and `#print axioms` for each indexed declaration. The allowed
foundations are `propext`, `Classical.choice` and `Quot.sound`.

## Proof guide

| Paper | Grade | Entry module | Indexed claims |
|---|---|---|---:|
| [exact-polynomial-attention](./coverage.md#exact-polynomial-attention) | A | [ResultsPolynomialAttention](./MatrixComplexityLean/ResultsPolynomialAttention.lean) | 17 |
| [strassen-and-tensor-attention](./coverage.md#strassen-and-tensor-attention) | B | [ResultsStrassenTensor](./MatrixComplexityLean/ResultsStrassenTensor.lean) | 23 |
| [arbitrarily-accurate-softmax-attention](./coverage.md#arbitrarily-accurate-softmax-attention) | B | [ResultsAttentionPrecision](./MatrixComplexityLean/ResultsAttentionPrecision.lean) | 12 |
| [preprocessed-softmax-attention](./coverage.md#preprocessed-softmax-attention) | B | [ResultsPreprocessedAttention](./MatrixComplexityLean/ResultsPreprocessedAttention.lean) | 11 |
| [exact-transformer-cache-updates](./coverage.md#exact-transformer-cache-updates) | B | [ResultsCacheUpdates](./MatrixComplexityLean/ResultsCacheUpdates.lean) | 13 |
| [memory-recomputation-attention](./coverage.md#memory-recomputation-attention) | A | [ResultsMemoryRecomputation](./MatrixComplexityLean/ResultsMemoryRecomputation.lean) | 10 |
| [unrestricted-attention-io](./coverage.md#unrestricted-attention-io) | B | [ResultsAttentionIO](./MatrixComplexityLean/ResultsAttentionIO.lean) | 17 |
| [exact-batched-top1](./coverage.md#exact-batched-top1) | B | [ResultsBatchedTop1](./MatrixComplexityLean/ResultsBatchedTop1.lean) | 13 |
| [softmax-sampling-min-entropy](./coverage.md#softmax-sampling-min-entropy) | B | [ResultsSoftmaxSampling](./MatrixComplexityLean/ResultsSoftmaxSampling.lean) | 5 |
| [exact-ridge-prediction](./coverage.md#exact-ridge-prediction) | B | [ResultsRidge](./MatrixComplexityLean/ResultsRidge.lean) | 10 |
| [deterministic-matrix-product-verification](./coverage.md#deterministic-matrix-product-verification) | B | [ResultsDeterministicVerification](./MatrixComplexityLean/ResultsDeterministicVerification.lean) | 6 |
| [limited-randomness](./coverage.md#limited-randomness) | B | [ResultsLimitedRandomness](./MatrixComplexityLean/ResultsLimitedRandomness.lean) | 38 |
| [delta-rule-work-depth](./coverage.md#delta-rule-work-depth) | A | [ResultsDeltaRule](./MatrixComplexityLean/ResultsDeltaRule.lean) | 6 |
| [exact-per-example-gradient-clipping](./coverage.md#exact-per-example-gradient-clipping) | A | [ResultsClipping](./MatrixComplexityLean/ResultsClipping.lean) | 10 |

The [earlier supporting results](./supporting-results.md) document the initial
library. Shared modules include the [bilinear model](./MatrixComplexityLean/BilinearAlgorithms.lean),
[exact and border rank](./MatrixComplexityLean/TensorRank.lean) and
[asymptotic costs](./MatrixComplexityLean/AsymptoticCosts.lean). See the
[upstream notes](./upstream.md) for the separate, optional rank adapter.
The main build has no dependency on a local upstream checkout.

## Regenerate and check paper archives

[The catalogue](./papers.json) records the links between publications and
declarations. Run [the packaging script](./scripts/paper_bundles.py) with Python
3.11 or newer. Both output directories must be outside the checkout.

```sh
python scripts/paper_bundles.py --coverage
python scripts/paper_bundles.py --paper softmax-sampling-min-entropy --out ../../lean-test --work ../../lean-test-build
```

After committing the reviewed catalogue, coverage, proof sources and build
configuration, run the full check from that commit.

```sh
python scripts/paper_bundles.py --release --out ../../lean-release --work ../../lean-release-build
```

The script includes only the entry's local imports and rejects cross-paper entry
imports. It checks the paper hashes, extracts each final ZIP into a new directory,
builds every bundled module and compares the declaration audit and verification
record. It writes a JSON receipt per paper and a `SHA256SUMS` file alongside the ZIPs.

An external `.lake/packages` directory at the locked Git revisions can be supplied
with `--cache`. Only the third-party packages are shared. `--previous` accepts a
directory of verified archives and receipts to predict the audit for unchanged
compilation inputs. Alternatively, `--audit-dir` accepts local transcripts named
`<paper-id>.audit.txt`. Every final archive still receives a clean build and audit.
If a predicted transcript differs, the script repackages the fresh output and
checks the resulting ZIP in another new directory.
`--resume` rechecks the contents of completed bundles from an interrupted run
at the same commit. Use `--jobs` to set the number of simultaneous projects.
