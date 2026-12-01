/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.Conic

/-!
# Maximum-determinant matrix completion

Log-determinant maximization with two conic reformulations and checks of
equivalence, conic structure, and recovery.
-/

@[expose] public section

namespace Paper.CovarianceCompletion

open Morew
noncomputable section

/-- Complete the missing covariance while retaining strict positive definiteness. -/
def maxDet (a b : ℝ) :=
  problem (X : SymmMatrix 3)
    maximize Fn.logDet X.toMatrix
    subject to
      dom : X.toMatrix.PosDef
      diag : (fun i => X.toMatrix i i) = (fun _ : Fin 3 => (1 : ℝ))
      obs1 : X.toMatrix 0 1 = a
      obs2 : X.toMatrix 1 2 = b

variable (a b : ℝ)

-- Certify the domain and log-determinant hypograph separately.
reformulation maxDetConic : (maxDet a b) := by
  hypograph t as logDet_bound
  conic

#printp maxDetConic

example : GlobalEquiv (maxDet a b) (maxDetConic a b) :=
  maxDetConic.equiv a b

example : IsConic (maxDetConic a b) := maxDetConic.isConic a b

example : (maxDetConic.conicForm a b).data.toProblem = maxDetConic a b :=
  (maxDetConic.conicForm a b).represents

example (z : FeasiblePoint (maxDetConic a b)) :
    ((maxDetConic.equiv a b).backward.map z).val = z.val.1.1.1 := rfl

example (z : FeasiblePoint (maxDetConic a b))
    (hz : (maxDetConic a b).IsGlobalOptimum z) :
    (maxDet a b).IsGlobalOptimum
      ((maxDetConic.equiv a b).backward.map z) :=
  (maxDetConic.equiv a b).map_isGlobalOptimum_backward hz

-- Use the hypograph representation to discharge the redundant domain constraint.
reformulation maxDetReduced : (maxDet a b) := by
  hypograph t as logDet_bound
  conic at logDet_bound
  remove at dom using (by
    intro point retained
    exact ((Morew.Conic.LogDet.hypograph_iff point.1.1.toMatrix point.1.2
      (by decide)).mpr ⟨point.2.1, point.2.2, retained.2.2.2⟩).1)
  conic

#printp maxDetReduced

example : GlobalEquiv (maxDet a b) (maxDetReduced a b) :=
  maxDetReduced.equiv a b

example : IsConic (maxDetReduced a b) := maxDetReduced.isConic a b

example : (maxDetReduced.conicForm a b).data.toProblem = maxDetReduced a b :=
  (maxDetReduced.conicForm a b).represents

example (z : FeasiblePoint (maxDetReduced a b)) :
    ((maxDetReduced.equiv a b).backward.map z).val = z.val.1.1 := rfl

example (z : FeasiblePoint (maxDetReduced a b))
    (hz : (maxDetReduced a b).IsGlobalOptimum z) :
    (maxDet a b).IsGlobalOptimum
      ((maxDetReduced.equiv a b).backward.map z) :=
  (maxDetReduced.equiv a b).map_isGlobalOptimum_backward hz

-- The finite family of exponential constraints is stored as one row.
example : (maxDetConic.conicForm a b).data.rowCount = 7 := rfl
example : (maxDetReduced.conicForm a b).data.rowCount = 6 := rfl

end
end Paper.CovarianceCompletion
