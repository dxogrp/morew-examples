module

import Morew.Reformulation.Conic

/-!
# Robust multiplicative calibration

Huber fitting of logarithmic residuals, with a conic reformulation and
checks of equivalence, conic structure, and recovery.
-/

open Morew
noncomputable section

def calibration (a b c : Fin m → ℝ) (M : ℝ) :=
  problem (x y : ℝ)
    minimize ∑ i, Fn.huber M (a i * Real.log x + b i * Real.log y - c i)
    subject to
      pos_x : 0 < x
      pos_y : 0 < y

variable (a b c : Fin m → ℝ) (M : ℝ) (hM : 0 ≤ M)

reformulation calibrationConic :
    (calibration a b c M) := by
  substitute x := Real.exp u
  substitute y := Real.exp v
  epigraph t as loss
  conic

#printp calibrationConic

example : GlobalEquiv (calibration a b c M)
    (calibrationConic a b c M) :=
  calibrationConic.equiv a b c M hM

example : IsConic (calibrationConic a b c M) :=
  calibrationConic.isConic a b c M

example : (calibrationConic.conicForm a b c M).data.toProblem = calibrationConic a b c M :=
  (calibrationConic.conicForm a b c M).represents

example (z : FeasiblePoint (calibrationConic a b c M)) :
    ((calibrationConic.equiv a b c M hM).backward.map z).val =
      (Real.exp z.val.1.1.1, Real.exp z.val.1.1.2) := rfl

example (z : FeasiblePoint (calibrationConic a b c M))
    (hz : (calibrationConic a b c M).IsGlobalOptimum z) :
    (calibration a b c M).IsGlobalOptimum
      ((calibrationConic.equiv a b c M hM).backward.map z) :=
  (calibrationConic.equiv a b c M hM).map_isGlobalOptimum_backward hz
