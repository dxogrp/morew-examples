/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.Conic

/-!
# Log-sum-exp with a Euclidean norm constraint

Minimize `log (∑ i, exp ((A x + b)ᵢ))` subject to `‖B x - d‖₂ ≤ R`.
Introduce an objective bound `t` and auxiliary values `uᵢ`. The target has
`((A x + b)ᵢ - t, 1, uᵢ) ∈ EXP`, `∑ i, uᵢ ≤ 1`, and `(R, B x - d) ∈ SOC`.
The log-sum-exp requires `m > 0`; equivalence needs no sign assumption on `R`.
Recovery discards `t` and `u`.

Compose the log-sum-exp and norm recipes from
[MOSEK §5.2.6](https://docs.mosek.com/modeling-cookbook/expo.html#log-sum-exp) and
[§3.2.2](https://docs.mosek.com/modeling-cookbook/cqo.html#euclidean-norms).
-/

@[expose] public section

namespace Paper.LogSumExp

open Morew Matrix
noncomputable section

/-- The source model with fixed real data and a vector decision variable. -/
def source (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (d : Fin k → ℝ) (R : ℝ) :=
  problem (x : Fin n → ℝ)
    minimize Fn.logSumExp (A *ᵥ x + b)
    subject to radius : Fn.norm2 (B *ᵥ x - d) ≤ R

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
  (B : Matrix (Fin k) (Fin n) ℝ) (d : Fin k → ℝ) (R : ℝ) (hm : 0 < m)

reformulation conicTarget : (source A b B d R) := by
  epigraph t as loss
  conic at loss using (Morew.Conic.Exponential.logSumExpEpigraph hm)
  conic

#printp conicTarget

example : GlobalEquiv (source A b B d R) (conicTarget A b B d R) :=
  conicTarget.equiv A b B d R hm

example : IsConic (conicTarget A b B d R) := conicTarget.isConic A b B d R

example : (conicTarget.conicForm A b B d R).data.toProblem = conicTarget A b B d R :=
  (conicTarget.conicForm A b B d R).represents

example (z : FeasiblePoint (conicTarget A b B d R)) :
    ((conicTarget.equiv A b B d R hm).backward.map z).val = z.val.1.1 := rfl

end
end Paper.LogSumExp
