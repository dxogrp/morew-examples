module

import Morew.Reformulation.Conic
import Morew.Reformulation.NLP

/-!
# Three reformulations of ridge regression

Smooth NLP, quadratic-conic, and conic formulations of constrained
ridge regression.
-/

open Morew Matrix
noncomputable section

def source (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) (d : Fin k → ℝ) (lam : ℝ) :=
  problem (x : Fin n → ℝ)
    let loss := Fn.norm2 (A *ᵥ x - b) ^ 2
    let penalty := Fn.norm2 x ^ 2
    minimize loss + lam * penalty
    subject to balance : C *ᵥ x = d

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
  (C : Matrix (Fin k) (Fin n) ℝ) (d : Fin k → ℝ) (lam : ℝ)

reformulation smoothTarget : (source A b C d lam) := by
  nlp

#printp smoothTarget

example : GlobalEquiv (source A b C d lam) (smoothTarget A b C d lam) :=
  smoothTarget.equiv A b C d lam

example : IsSmoothNLP (smoothTarget A b C d lam) :=
  smoothTarget.isSmoothNLP A b C d lam

example : (smoothTarget.nlpForm A b C d lam).data.toProblem = smoothTarget A b C d lam :=
  (smoothTarget.nlpForm A b C d lam).represents

example (z : FeasiblePoint (smoothTarget A b C d lam)) :
    ((smoothTarget.equiv A b C d lam).backward.map z).val = z.val := rfl

variable (hlam : 0 ≤ lam)

reformulation quadraticTarget : (source A b C d lam) := by
  qconic

#printp quadraticTarget

reformulation conicTarget : (source A b C d lam) := by
  epigraph t at loss as lossBound
  epigraph s at penalty as penaltyBound
  conic

#printp conicTarget

example : GlobalEquiv (source A b C d lam) (quadraticTarget A b C d lam) :=
  quadraticTarget.equiv A b C d lam

example : GlobalEquiv (source A b C d lam) (conicTarget A b C d lam) :=
  conicTarget.equiv A b C d lam hlam

example : IsQuadConic (quadraticTarget A b C d lam) :=
  quadraticTarget.isQuadConic A b C d lam hlam

example : IsConic (conicTarget A b C d lam) := conicTarget.isConic A b C d lam

example (z : FeasiblePoint (quadraticTarget A b C d lam)) :
    ((quadraticTarget.equiv A b C d lam).backward.map z).val = z.val := rfl

example (z : FeasiblePoint (conicTarget A b C d lam)) :
    ((conicTarget.equiv A b C d lam hlam).backward.map z).val = z.val.1.1 := rfl
