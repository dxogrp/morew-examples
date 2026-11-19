/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.Conic

/-!
# Schur-complement reformulation

For fixed `A ≻ 0`, minimize `t` subject to `t I - Bᵀ A⁻¹ B ⪰ 0`.
The Schur complement replaces this constraint by the affine block matrix
`[A, B; Bᵀ, t I] ⪰ 0`. The rule works in arbitrary dimensions; the problem
below uses two-by-two matrices. Both the variables and objective are retained.

Adapted from the
[pinned Morew example](https://github.com/dxogrp/morew/blob/f242dd11444609c2d4de895946917bd545ce3854/Examples/Advanced/Schur.lean).
-/

@[expose] public section

namespace Paper.Schur

open Morew Morew.Conic
noncomputable section

/-- Package the Schur-complement identity as an exact constraint representation. -/
def schurCertificate {m n : Nat} (A : SymmetricMatrix m) (hA : A.toMatrix.PosDef) :
    ConstraintRepr (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ =>
      (Matrix.diagonal (fun _ : Fin n => p.2) - p.1.transpose * A.toMatrix⁻¹ * p.1).PosSemidef) :=
  .ofIff (fun p =>
    SymmetricMatrix.fromBlocks A p.1
      (SymmetricMatrix.ofMatrix (Matrix.diagonal (fun _ : Fin n => p.2))
        (Matrix.isSymm_diagonal _)) ∈ PSD (m + n)) (by
      intro p
      exact schurComplement_mem_iff A p.1
        (SymmetricMatrix.ofMatrix (Matrix.diagonal (fun _ : Fin n => p.2))
          (Matrix.isSymm_diagonal _)) hA)

/-- The matrix inequality before applying the Schur-complement rule. -/
def schurModel (A : SymmetricMatrix 2) :=
  problem (B : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    minimize t
    subject to
      schur : (Matrix.diagonal (fun _ : Fin 2 => t) - B.transpose * A.toMatrix⁻¹ * B).PosSemidef

variable (A : SymmetricMatrix 2) (hA : A.toMatrix.PosDef)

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

end
end Paper.Schur
