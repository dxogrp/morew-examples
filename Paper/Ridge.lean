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

def ridge (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (C : Matrix (Fin k) (Fin n) ℝ) (d : Fin k → ℝ) (lam : ℝ) :=
  problem (x : Fin n → ℝ)
    let loss := Fn.norm2 (A *ᵥ x - b) ^ 2
    let penalty := Fn.norm2 x ^ 2
    minimize loss + lam * penalty
    subject to balance : C *ᵥ x = d

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
  (C : Matrix (Fin k) (Fin n) ℝ) (d : Fin k → ℝ) (lam : ℝ)

reformulation ridgeNLP : (ridge A b C d lam) := by
  nlp

#printp ridgeNLP

example : GlobalEquiv (ridge A b C d lam) (ridgeNLP A b C d lam) :=
  ridgeNLP.equiv A b C d lam

example : IsSmoothNLP (ridgeNLP A b C d lam) :=
  ridgeNLP.isSmoothNLP A b C d lam

example : (ridgeNLP.nlpForm A b C d lam).data.toProblem = ridgeNLP A b C d lam :=
  (ridgeNLP.nlpForm A b C d lam).represents

example (z : FeasiblePoint (ridgeNLP A b C d lam)) :
    ((ridgeNLP.equiv A b C d lam).backward.map z).val = z.val := rfl

variable (hlam : 0 ≤ lam)

reformulation ridgeQuadConic : (ridge A b C d lam) := by
  qconic

#printp ridgeQuadConic

reformulation ridgeConic : (ridge A b C d lam) := by
  epigraph t at loss as lossBound
  epigraph s at penalty as penaltyBound
  conic

#printp ridgeConic

example : GlobalEquiv (ridge A b C d lam) (ridgeQuadConic A b C d lam) :=
  ridgeQuadConic.equiv A b C d lam

example : GlobalEquiv (ridge A b C d lam) (ridgeConic A b C d lam) :=
  ridgeConic.equiv A b C d lam hlam

example : IsQuadConic (ridgeQuadConic A b C d lam) :=
  ridgeQuadConic.isQuadConic A b C d lam hlam

example : IsConic (ridgeConic A b C d lam) := ridgeConic.isConic A b C d lam

example (z : FeasiblePoint (ridgeQuadConic A b C d lam)) :
    ((ridgeQuadConic.equiv A b C d lam).backward.map z).val = z.val := rfl

example (z : FeasiblePoint (ridgeConic A b C d lam)) :
    ((ridgeConic.equiv A b C d lam hlam).backward.map z).val = z.val.1.1 := rfl
