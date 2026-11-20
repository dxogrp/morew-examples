# Morew examples

Checked Lean examples accompanying the Morew paper. The files follow the paper's
order, from the scalar tutorial and reusable rules to complete applications.
Morew and its dependencies are pinned in `lakefile.toml` and `lake-manifest.json`.

| Paper section | File | Demonstration |
| --- | --- | --- |
| 2 | [Guide.lean](Paper/Guide.lean) | Modeling, verified transformations, optimality transfer, and reusable rules |
| 3.1 | [Rules.lean](Paper/Rules.lean) | Six modeling identities with textbook and software-source correspondence |
| 3.2 | [Calibration.lean](Paper/Calibration.lean) | Exponential substitutions, objective epigraph, and chained conic reformulation |
| 3.3 | [Ridge.lean](Paper/Ridge.lean) | Ridge regression as a smooth NLP, a quadratic-conic problem, or a conic problem |
| 3.4 | [Lasso.lean](Paper/Lasso.lean) | ℓ₁-regularized least squares with quadratic-conic and conic targets |
| 3.5 | [LogSumExp.lean](Paper/LogSumExp.lean) | Objective epigraph with exponential-cone and second-order-cone rewrites |
| 3.6 | [Schur.lean](Paper/Schur.lean) | Schur-complement theorem packaged as an affine semidefinite rewrite |
| 3.7 | [Nonlinear.lean](Paper/Nonlinear.lean) | Smooth representation of an absolute-value constraint in a nonconvex problem |

The examples state their assumptions and check equivalence, target structure,
and recovery. References to Morew, the MOSEK recipes, and selected CVXPY
canonicalizers appear beside the formulas. Lean proves the mathematical
identities; source inspection establishes correspondence with the cited
software branches.

Morew/CVXPY write exponential-cone coordinates as `(x, y, z)` with
`y * exp(x / y) ≤ z` for `y > 0`; MOSEK writes them as `(z, y, x)`.

With Lean installed through elan, use the pinned toolchain and dependencies:

```sh
lake exe cache get
lake build
```
