module

import Morew.Reformulation.Conic

/-!
# Two reformulations of LASSO

Quadratic-conic and conic formulations of least squares with
one-norm regularization.
-/

open Morew Matrix
noncomputable section

def lasso (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ) :=
  problem (x : Fin n → ℝ)
    minimize Fn.norm2 (A *ᵥ x - b) ^ 2 + lam * Fn.norm1 x

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
  (lam : ℝ) (hlam : 0 ≤ lam)

reformulation lassoQuadConic : (lasso A b lam) := by
  epigraph s at (Fn.norm1 x) as regularizer
  qconic

#printp lassoQuadConic

reformulation lassoConic : (lasso A b lam) := by
  epigraph s at (Fn.norm1 x) as regularizer
  epigraph t at (Fn.norm2 (A *ᵥ x - b) ^ 2) as loss
  conic

#printp lassoConic

example : GlobalEquiv (lasso A b lam) (lassoQuadConic A b lam) :=
  lassoQuadConic.equiv A b lam hlam

example : GlobalEquiv (lasso A b lam) (lassoConic A b lam) :=
  lassoConic.equiv A b lam hlam

example : IsQuadConic (lassoQuadConic A b lam) := lassoQuadConic.isQuadConic A b lam
example : IsConic (lassoConic A b lam) := lassoConic.isConic A b lam

example (z : FeasiblePoint (lassoQuadConic A b lam)) :
    ((lassoQuadConic.equiv A b lam hlam).backward.map z).val = z.val.1.1 := rfl

example (z : FeasiblePoint (lassoConic A b lam)) :
    ((lassoConic.equiv A b lam hlam).backward.map z).val = z.val.1.1.1 := rfl
