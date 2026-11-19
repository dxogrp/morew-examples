# Morew examples

Checked examples for the first Morew paper and user guide. The teaching modules
demonstrate individual APIs; the applications compose transformations and use
their equivalence and recovery certificates. Morew is pinned in `lakefile.toml`.

| File | Demonstration |
| --- | --- |
| [Guide.lean](Paper/Guide.lean) | Modeling, transformation commands, feasible representatives, recovery, and a proved optimum |
| [Extensions.lean](Paper/Extensions.lean) | Custom representations and substitutions, finite-sum composition, explicit bound evidence, and objective certificates |
| [Calibration.lean](Paper/Calibration.lean) | The paper's exponential substitutions, objective epigraph, and chained conic reformulation |
| [Ridge.lean](Paper/Ridge.lean) | Equality-constrained ridge regression as a smooth NLP, a quadratic-conic problem, or a conic problem |
| [Lasso.lean](Paper/Lasso.lean) | ℓ₁-regularized least squares, retaining the quadratic loss or introducing a rotated cone constraint |
| [LogSumExp.lean](Paper/LogSumExp.lean) | Compose an objective epigraph with exponential-cone and second-order-cone rewrites |
| [Schur.lean](Paper/Schur.lean) | Use the Schur complement to obtain an affine semidefinite constraint |
| [Nonlinear.lean](Paper/Nonlinear.lean) | Replace an absolute-value bound by smooth inequalities in a nonconvex problem |
| [Rules.lean](Paper/Rules.lean) | Six mathematical rewrite identities, with textbook and selected software-source correspondence |

References to the Morew source and MOSEK recipes appear beside the examples,
with their mathematical assumptions.
The identities also link to selected CVXPY canonicalizers at a fixed commit;
their correspondence is checked manually. Lean proves the mathematical
statements and problem equivalences, not Python execution, optional variable
metadata, or numerical initialization. Reusable additions are candidates for
later inclusion in Morew; the companion currently builds against its existing pin.

Morew/CVXPY write exponential-cone coordinates as `(x, y, z)` with
`y * exp(x / y) ≤ z` for `y > 0`; MOSEK writes them as `(z, y, x)`.

With Lean installed through elan, use the pinned toolchain and dependencies:

```sh
lake exe cache get
lake build
```
