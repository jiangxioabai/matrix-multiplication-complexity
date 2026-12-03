# Reused Lean developments

The focused
[`matrix-multiplication-all-fields`](https://github.com/selanavot/matrix-multiplication-all-fields)
Lean project includes a formal proof of the all-fields matrix-multiplication
upper bound. Its theorem is
[`omega_le_nine_quarters`](https://github.com/selanavot/matrix-multiplication-all-fields/blob/620b5ed9405eff8c2ac780271b811e75ee088b76/lean/OAI/LinearAlgebra/MatrixMultiplication/AllFields.lean),
at pinned source commit
[`620b5ed9405eff8c2ac780271b811e75ee088b76`](https://github.com/selanavot/matrix-multiplication-all-fields/tree/620b5ed9405eff8c2ac780271b811e75ee088b76).
It proves that over every field the square arithmetic matrix-multiplication
exponent is at most `9/4`; it is an upper bound and does not establish equality.

This theorem is recorded as an external reference, not imported into this
project's build. The upstream dependency also compiles a large fixed-point
development with a broad Mathlib import. The upstream package provides exact
rank and arithmetic-program statements supporting its result, and its audit
documentation reports only Lean's standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

The cited package uses Lean 4.34.1 and Mathlib commit
`d13f23b723b8a846827a245b89c10fc7d3f11612`, matching this project's toolchain
and Mathlib version. Its result does not prove the thirteen paper-specific
asymptotic theorems, border-rank lower bounds, or attention, sampling, memory,
verification, and learning reductions in this repository. Those remain
separate proof obligations here.
