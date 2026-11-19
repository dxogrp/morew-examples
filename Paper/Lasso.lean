/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.Conic

/-!
# Two reformulations of LASSO

Minimize `‖A x - b‖₂² + λ ‖x‖₁`, with `λ ≥ 0`.
Bound the regularizer by `r`, using `x ≤ z`, `-x ≤ z`, and `∑ j, zⱼ ≤ r`.
The first script retains the quadratic loss. The second also bounds the loss by
`t`, adding `(t, 1/2, A x - b) ∈ RSOC` with affine objective `t + λ r`.
Both recovery maps discard the introduced bounds and auxiliary vector.

These steps compose the LASSO recipes in the
[MOSEK Portfolio Optimization Cookbook §12.2.1.2](https://docs.mosek.com/portfolio-cookbook/regression.html#lasso-regularization),
with reference vector zero. Our regularizer epigraph uses `∑ j, zⱼ ≤ r`;
the cookbook uses equality for that slack.
-/

@[expose] public section

namespace Paper.Lasso

open Morew Matrix
noncomputable section

/-- Least squares with a nonnegative one-norm regularization weight. -/
def source (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ) :=
  problem (x : Fin n → ℝ)
    minimize Fn.norm2 (A *ᵥ x - b) ^ 2 + lam * Fn.norm1 x

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
  (lam : ℝ) (hlam : 0 ≤ lam)

reformulation quadraticTarget : (source A b lam) := by
  epigraph r at (Fn.norm1 x) as regularizer
  qconic

#printp quadraticTarget

reformulation conicTarget : (source A b lam) := by
  epigraph r at (Fn.norm1 x) as regularizer
  epigraph t at (Fn.norm2 (A *ᵥ x - b) ^ 2) as loss
  conic

#printp conicTarget

example : GlobalEquiv (source A b lam) (quadraticTarget A b lam) :=
  quadraticTarget.equiv A b lam hlam

example : GlobalEquiv (source A b lam) (conicTarget A b lam) :=
  conicTarget.equiv A b lam hlam

example : IsQuadConic (quadraticTarget A b lam) := quadraticTarget.isQuadConic A b lam
example : IsConic (conicTarget A b lam) := conicTarget.isConic A b lam

example (z : FeasiblePoint (quadraticTarget A b lam)) :
    ((quadraticTarget.equiv A b lam hlam).backward.map z).val = z.val.1.1 := rfl

example (z : FeasiblePoint (conicTarget A b lam)) :
    ((conicTarget.equiv A b lam hlam).backward.map z).val = z.val.1.1.1 := rfl

end
end Paper.Lasso
