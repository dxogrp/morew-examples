module

import Morew.Reformulation.Conic

/-!
# Schur-complement reformulation

A Schur-complement representation used to certify a semidefinite reformulation.
-/

open Morew Morew.Conic
noncomputable section

/-- Exact Schur-complement representation. -/
def schurCertificate {m n : Nat} (A : SymmMatrix m) (hA : A.toMatrix.PosDef) :
    ConstraintRepr (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ =>
      (Matrix.diagonal (fun _ : Fin n => p.2) - p.1.transpose * A.toMatrix⁻¹ * p.1).PosSemidef) :=
  .ofIff (fun p =>
    SymmMatrix.fromBlocks A p.1
      (SymmMatrix.ofMatrix (Matrix.diagonal (fun _ : Fin n => p.2))
        (Matrix.isSymm_diagonal _)) ∈ PSD (m + n)) (by
      intro p
      exact schurComplement_mem_iff A p.1
        (SymmMatrix.ofMatrix (Matrix.diagonal (fun _ : Fin n => p.2))
          (Matrix.isSymm_diagonal _)) hA)

def schurModel (A : SymmMatrix 2) :=
  problem (B : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    minimize t
    subject to
      schur : (Matrix.diagonal (fun _ : Fin 2 => t) - B.transpose * A.toMatrix⁻¹ * B).PosSemidef

variable (A : SymmMatrix 2) (hA : A.toMatrix.PosDef)

reformulation schurConic : (schurModel A) := by
  conic at schur using schurCertificate
  conic

#printp schurConic

example : GlobalEquiv (schurModel A) (schurConic A) := schurConic.equiv A hA
example : IsConic (schurConic A) := schurConic.isConic A
example : (schurConic.conicForm A).data.toProblem = schurConic A :=
  (schurConic.conicForm A).represents

example (z : FeasiblePoint (schurConic A)) :
    ((schurConic.equiv A hA).backward.map z).val = z.val := rfl
