/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Rewrite.Polyhedral
import Morew.Conic.SecondOrder.Repr
import Morew.Conic.Exponential.Repr
import Morew.Conic.PSD.Repr

open Morew Real

/-!
Exact mathematical identities corresponding to the cited modeling formulas.
The software correspondence is checked by source inspection at the linked commit;
the proofs concern real-valued constraint formulas, not program execution,
variable-bound metadata, or numerical initialization. The quotient identity is
a textbook modeling case. All proofs reuse existing Morew results.
-/

/-
[MOSEK §2.2.2](https://docs.mosek.com/modeling-cookbook/linear.html#absolute-value).
[CVXPY abs_canon](https://github.com/cvxpy/cvxpy/blob/261539f84a75cc6e1b99a320548679a6bfd43b78/cvxpy/reductions/eliminate_pwl/canonicalizers/abs_canon.py#L23): real scalar input.
-/
example (x t : ℝ) : |x| ≤ t ↔ x ≤ t ∧ -x ≤ t := by
  simpa only [Rewrite.absEpigraph, exists_const] using
    Rewrite.absEpigraph.source_iff_exists x t

/-
[MOSEK §3.2.2](https://docs.mosek.com/modeling-cookbook/cqo.html#euclidean-norms).
[CVXPY _pnorm_p2_canon](https://github.com/cvxpy/cvxpy/blob/261539f84a75cc6e1b99a320548679a6bfd43b78/cvxpy/reductions/dcp2cone/canonicalizers/pnorm_canon.py#L36): real vector input, p=2, axis=None.
This helper serves both pnorm_exact_canon and pnorm_approx_canon when p=2.
The mathematical theorem also covers an empty vector.
-/
example {n : Nat} (x : Fin n → ℝ) (t : ℝ) :
    Fn.norm2 x ≤ t ↔ (t, x) ∈ SOC n := by
  simpa only [Conic.SecondOrder.fnNorm2Epigraph, Conic.SecondOrder.normEpigraph,
    exists_const] using
    Conic.SecondOrder.fnNorm2Epigraph.source_iff_exists x t

/-
The quotient epigraph follows from the rotated-cone definition in
[MOSEK §3.1.2](https://docs.mosek.com/modeling-cookbook/cqo.html#rotated-quadratic-cones).
-/
example {n : Nat} (x : Fin n → ℝ) (y t : ℝ) (hy : 0 < y) :
    (∑ i, x i ^ 2) / y ≤ t ↔ (t, y / 2, x) ∈ RSOC n :=
  Conic.SecondOrder.sumSquares_div_le_iff x y t hy

/-
[MOSEK §5.2.1](https://docs.mosek.com/modeling-cookbook/expo.html#exponential),
with the first and third cone coordinates exchanged.
[CVXPY exp_canon](https://github.com/cvxpy/cvxpy/blob/261539f84a75cc6e1b99a320548679a6bfd43b78/cvxpy/reductions/dcp2cone/canonicalizers/exp_canon.py#L27).
-/
example (x t : ℝ) : exp x ≤ t ↔ (x, 1, t) ∈ EXP := by
  simpa only [Conic.Exponential.expEpigraph, exists_const] using
    Conic.Exponential.expEpigraph.source_iff_exists x t

/-
[MOSEK §5.2.6](https://docs.mosek.com/modeling-cookbook/expo.html#log-sum-exp),
with the same coordinate exchange and a nonempty vector.
[CVXPY log_sum_exp_canon](https://github.com/cvxpy/cvxpy/blob/261539f84a75cc6e1b99a320548679a6bfd43b78/cvxpy/reductions/dcp2cone/canonicalizers/log_sum_exp_canon.py#L26): nonempty real vector, axis=None.
It applies exp_canon to x-t and bounds the sum of the resulting auxiliaries by one.
-/
example {n : Nat} (hn : 0 < n) (x : Fin n → ℝ) (t : ℝ) :
    Fn.logSumExp x ≤ t ↔
      ∃ u : Fin n → ℝ, (∀ i, (x i - t, 1, u i) ∈ EXP) ∧ (∑ i, u i) ≤ 1 :=
  (Conic.Exponential.logSumExpEpigraph hn).source_iff_exists x t

/-
[MOSEK §6.2.2](https://docs.mosek.com/modeling-cookbook/sdo.html#eigenvalue-optimization).
[CVXPY lambda_max_canon](https://github.com/cvxpy/cvxpy/blob/261539f84a75cc6e1b99a320548679a6bfd43b78/cvxpy/reductions/dcp2cone/canonicalizers/lambda_max_canon.py#L29): real symmetric, unbatched input of positive dimension.
The additional equations used when symmetry is not known are outside this case.
-/
example {n : Nat} (hn : 0 < n)
    (A : {A : Matrix (Fin n) (Fin n) ℝ // A.IsSymm}) (t : ℝ) :
    Fn.lambdaMax A.1 ≤ t ↔ (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A.1).PosSemidef := by
  simpa only [Conic.Spectral.lambdaMaxEpigraph, exists_const] using
    (Conic.Spectral.lambdaMaxEpigraph hn).source_iff_exists A t
