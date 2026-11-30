/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.Conic

/-!
# Robust multiplicative calibration

Huber fitting of logarithmic residuals, with a conic reformulation and
checks of equivalence, conic structure, and recovery.
-/

@[expose] public section

namespace Paper.RobustCalibration

open Morew
noncomputable section

def robustCalibration (a b c : Fin m → ℝ) (M : ℝ) :=
  problem (x y : ℝ)
    minimize ∑ i, Fn.huber M (a i * Real.log x + b i * Real.log y - c i)
    subject to
      pos_x : 0 < x
      pos_y : 0 < y

variable (a b c : Fin m → ℝ) (M : ℝ) (hM : 0 ≤ M)

reformulation conicRobustCalibration :
    (robustCalibration a b c M) := by
  substitute x := Real.exp u
  substitute y := Real.exp v
  epigraph t as loss
  conic

#printp conicRobustCalibration

example : GlobalEquiv (robustCalibration a b c M)
    (conicRobustCalibration a b c M) :=
  conicRobustCalibration.equiv a b c M hM

example : IsConic (conicRobustCalibration a b c M) :=
  conicRobustCalibration.isConic a b c M

example : (conicRobustCalibration.conicForm a b c M).data.toProblem = conicRobustCalibration a b c M :=
  (conicRobustCalibration.conicForm a b c M).represents

example (z : FeasiblePoint (conicRobustCalibration a b c M)) :
    ((conicRobustCalibration.equiv a b c M hM).backward.map z).val =
      (Real.exp z.val.1.1.1, Real.exp z.val.1.1.2) := rfl

example (z : FeasiblePoint (conicRobustCalibration a b c M))
    (hz : (conicRobustCalibration a b c M).IsGlobalOptimum z) :
    (robustCalibration a b c M).IsGlobalOptimum
      ((conicRobustCalibration.equiv a b c M hM).backward.map z) :=
  (conicRobustCalibration.equiv a b c M hM).map_isGlobalOptimum_backward hz

end
end Paper.RobustCalibration
