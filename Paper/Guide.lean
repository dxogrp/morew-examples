/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation

/-!
# Problem modeling and transformations

Executable examples with checked printed outputs and certificates.
-/

@[expose] public section

namespace Paper.Guide

open Morew
noncomputable section

/-! ## Problem declarations -/

def minExp (a : ℝ) :=
  problem (x : ℝ)
    let cost := Real.exp x
    minimize cost
    subject to lower : a ≤ x

/--
info: problem (x : ℝ)
  let cost := Real.exp x
  minimize cost
  subject to
    lower : a ≤ x
-/
#guard_msgs in
#printp minExp

/-! ## Reduction syntax -/

variable (a : ℝ)

reformulation epiMinExp : (minExp a) := by
  epigraph t as epiBound

/--
info: problem (x t : ℝ)
  let cost := Real.exp x
  minimize t
  subject to
    lower : a ≤ x
    epiBound : cost ≤ t
-/
#guard_msgs in
#printp epiMinExp

example : GlobalEquiv (minExp a) (epiMinExp a) := epiMinExp.equiv a

/-! ### Subexpressions -/

def minExpPlusQuad (lam : ℝ) :=
  problem (x : ℝ)
    minimize Real.exp x + lam * x ^ 2

variable (lam : ℝ) (hlam : 0 ≤ lam)

reformulation epiMinExpPlusQuad : (minExpPlusQuad lam) := by
  epigraph t at (Real.exp x) as epiExp
  epigraph s at (x ^ 2) as epiQuad

/--
info: problem (x t s : ℝ)
  minimize t + lam * s
  subject to
    epiExp : Real.exp x ≤ t
    epiQuad : x ^ 2 ≤ s
-/
#guard_msgs in
#printp epiMinExpPlusQuad

/-! ## Certificates -/

theorem minExp_optimum :
    (minExp a).IsGlobalOptimum ⟨a, le_rfl⟩ := by
  let z : FeasiblePoint (epiMinExp a) := ⟨(a, Real.exp a), by
    change a ≤ a ∧ Real.exp a ≤ Real.exp a
    exact ⟨le_rfl, le_rfl⟩⟩
  have hz : (epiMinExp a).IsGlobalOptimum z := by
    intro w
    change Real.exp a ≤ w.val.2
    exact (Real.exp_le_exp.mpr w.property.1).trans w.property.2
  have h := (epiMinExp.equiv a).map_isGlobalOptimum_backward hz
  exact h

/-! ## Target formulations -/

reformulation conicMinExp : (epiMinExp a) := by
  conic

example : IsConic (conicMinExp a) := conicMinExp.isConic a

/--
info: problem (x t : ℝ)
  let cost := Real.exp x
  minimize t
  subject to
    lower : x - a ∈ ℝ₊
    epiBound_conic_1 : (x, 1, t) ∈ EXP
-/
#guard_msgs in
#printp conicMinExp

reformulation qconicMinExpPlusQuad : (minExpPlusQuad lam) := by
  epigraph t at (Real.exp x) as epiExp
  conic at epiExp
  qconic

/--
info: problem (x t : ℝ)
  minimize t + lam * x ^ 2
  subject to
    epiExp_conic_1 : (x, 1, t) ∈ EXP
-/
#guard_msgs in
#printp qconicMinExpPlusQuad

def absQuadBound :=
  problem (x t : ℝ)
    minimize t
    subject to bound : |x ^ 2 - 1| ≤ t

reformulation nlpAbsQuadBound : absQuadBound := by
  nlp at bound
  nlp

/--
info: problem (x t : ℝ)
  minimize t
  subject to
    bound_nlp_1 : x ^ 2 - 1 ≤ t
    bound_nlp_2 : -(x ^ 2 - 1) ≤ t
-/
#guard_msgs in
#printp nlpAbsQuadBound

/-! ## Constraint representations -/

def absDeviation (c x : ℝ) : ℝ := |x - c|

@[morew_conic, morew_nlp]
def absDeviationEpi (c : ℝ) :
    EpigraphRepr (absDeviation c) where
  Auxiliary := Unit
  target x t _ := x - c ≤ t ∧ -(x - c) ≤ t
  source_iff_exists x t := Rewrite.absEpigraph.source_iff_exists (x - c) t

/-! ### Use in reformulations -/

def absDeviationMin (c : ℝ) :=
  problem (x t : ℝ)
    minimize t
    subject to deviation : absDeviation c x ≤ t

variable (c : ℝ)

reformulation absDeviationMinConic : (absDeviationMin c) := by
  conic at deviation using absDeviationEpi
  conic

/--
info: problem (x t : ℝ)
  minimize t
  subject to
    deviation_conic_1 : t - (x - c) ∈ ℝ₊
    deviation_conic_2 : t + (x - c) ∈ ℝ₊
-/
#guard_msgs in
#printp absDeviationMinConic

/-! ### Use in proofs -/

example (c x t : ℝ) :
    absDeviation c x ≤ t ↔ x - c ≤ t ∧ -(x - c) ≤ t := by
  simpa only [absDeviationEpi, exists_const] using
    (absDeviationEpi c).source_iff_exists x t

/-! ## Additional certificate checks -/

example : GlobalEquiv (minExpPlusQuad lam) (epiMinExpPlusQuad lam) :=
  epiMinExpPlusQuad.equiv lam hlam

example (z : FeasiblePoint (epiMinExp a)) :
    ((epiMinExp.equiv a).backward.map z).val = z.val.1 := rfl

example : GlobalEquiv (minExp a) (conicMinExp a) :=
  (epiMinExp.equiv a).trans (conicMinExp.equiv a)

example : (conicMinExp.conicForm a).data.toProblem = conicMinExp a :=
  (conicMinExp.conicForm a).represents

example : GlobalEquiv (minExpPlusQuad lam) (qconicMinExpPlusQuad lam) :=
  qconicMinExpPlusQuad.equiv lam

example : IsQuadConic (qconicMinExpPlusQuad lam) :=
  qconicMinExpPlusQuad.isQuadConic lam hlam

example : (qconicMinExpPlusQuad.quadConicForm lam hlam).data.toProblem =
    qconicMinExpPlusQuad lam :=
  (qconicMinExpPlusQuad.quadConicForm lam hlam).represents

example : GlobalEquiv absQuadBound nlpAbsQuadBound := nlpAbsQuadBound.equiv
example : IsSmoothNLP nlpAbsQuadBound := nlpAbsQuadBound.isSmoothNLP
example : nlpAbsQuadBound.nlpForm.data.toProblem = nlpAbsQuadBound :=
  nlpAbsQuadBound.nlpForm.represents

example : GlobalEquiv (absDeviationMin c) (absDeviationMinConic c) :=
  absDeviationMinConic.equiv c

example : IsConic (absDeviationMinConic c) := absDeviationMinConic.isConic c

-- Registration also makes the custom representation available automatically.
reformulation absDeviationMinAutomatic : (absDeviationMin c) := by
  conic

example : GlobalEquiv (absDeviationMin c) (absDeviationMinAutomatic c) :=
  absDeviationMinAutomatic.equiv c

example : (absDeviationMinAutomatic.conicForm c).data.toProblem =
    absDeviationMinAutomatic c :=
  (absDeviationMinAutomatic.conicForm c).represents

end
end Paper.Guide
