/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.Conic

/-!
# Multiplicative calibration

For positive measurements `zᵢ`, fit `x, y > 0` to `zᵢ ≈ x ^ aᵢ * y ^ bᵢ`
and set `cᵢ = log zᵢ`.
Substituting `x = exp u`, `y = exp v` turns the logarithmic residual into
`aᵢ u + bᵢ v - cᵢ`. Bound its sum of squares by `t`, then represent that bound
by `(t, 1/2, a u + b v - c) ∈ RSOC`. Recovery maps `(u, v, t)` to `(exp u, exp v)`.

This records the paper's calibration example, adapted from the
[pinned Morew example](https://github.com/dxogrp/morew/blob/f242dd11444609c2d4de895946917bd545ce3854/Examples/Applications/Calibration.lean).
-/

@[expose] public section

namespace Paper.Calibration

open Morew
noncomputable section

/-- Fit squared logarithmic residuals on the positive parameter domain. -/
def calibration (a b c : Fin m → ℝ) :=
  problem (x y : ℝ)
    minimize ∑ i, (a i * Real.log x + b i * Real.log y - c i) ^ 2
    subject to
      positiveX : 0 < x
      positiveY : 0 < y

variable (a b c : Fin m → ℝ)

reformulation logEpigraphCalibration : (calibration a b c) := by
  substitute x := Real.exp u
  substitute y := Real.exp v
  epigraph t as residualBound

#printp logEpigraphCalibration

reformulation conicCalibration : (logEpigraphCalibration a b c) := by
  conic at residualBound
  rename residualBound_conic_1 to residualCone
  conic

#printp conicCalibration

/-- Compose the substitutions and epigraph step with the subsequent cone rewrite. -/
def calibrationEquivConic : GlobalEquiv (calibration a b c) (conicCalibration a b c) :=
  (logEpigraphCalibration.equiv a b c).trans (conicCalibration.equiv a b c)

example : IsConic (conicCalibration a b c) := conicCalibration.isConic a b c

example : (conicCalibration.conicForm a b c).data.toProblem = conicCalibration a b c :=
  (conicCalibration.conicForm a b c).represents

example (z : FeasiblePoint (conicCalibration a b c)) :
    ((calibrationEquivConic a b c).backward.map z).val =
      (Real.exp z.val.1.1, Real.exp z.val.1.2) := rfl

end
end Paper.Calibration
