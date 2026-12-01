module

import Morew.Reformulation

/-!
# Problem modeling and transformations

Executable examples with checked printed outputs and certificates.
-/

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

reformulation minExpEpi : (minExp a) := by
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
#printp minExpEpi

example : GlobalEquiv (minExp a) (minExpEpi a) := minExpEpi.equiv a

/-! ### Subexpressions -/

def expPlusSq (lam : ℝ) :=
  problem (x : ℝ)
    minimize Real.exp x + lam * x ^ 2

variable (lam : ℝ) (hlam : 0 ≤ lam)

reformulation expPlusSqEpi : (expPlusSq lam) := by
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
#printp expPlusSqEpi

/-! ## Certificates -/

theorem minExp_optimum :
    (minExp a).IsGlobalOptimum ⟨a, le_rfl⟩ := by
  let z : FeasiblePoint (minExpEpi a) := ⟨(a, Real.exp a), by
    change a ≤ a ∧ Real.exp a ≤ Real.exp a
    exact ⟨le_rfl, le_rfl⟩⟩
  have hz : (minExpEpi a).IsGlobalOptimum z := by
    intro w
    change Real.exp a ≤ w.val.2
    exact (Real.exp_le_exp.mpr w.property.1).trans w.property.2
  have h := (minExpEpi.equiv a).map_isGlobalOptimum_backward hz
  exact h

/-! ## Target formulations -/

reformulation minExpConic : (minExpEpi a) := by
  conic

example : IsConic (minExpConic a) := minExpConic.isConic a

/--
info: problem (x t : ℝ)
  let cost := Real.exp x
  minimize t
  subject to
    lower : x - a ∈ ℝ₊
    epiBound_conic_1 : (x, 1, t) ∈ EXP
-/
#guard_msgs in
#printp minExpConic

reformulation expPlusSqQuadConic : (expPlusSq lam) := by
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
#printp expPlusSqQuadConic

def absQuadBound :=
  problem (x t : ℝ)
    minimize t
    subject to bound : |x ^ 2 - 1| ≤ t

reformulation absQuadBoundNLP : absQuadBound := by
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
#printp absQuadBoundNLP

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

example : GlobalEquiv (expPlusSq lam) (expPlusSqEpi lam) :=
  expPlusSqEpi.equiv lam hlam

example (z : FeasiblePoint (minExpEpi a)) :
    ((minExpEpi.equiv a).backward.map z).val = z.val.1 := rfl

example : GlobalEquiv (minExp a) (minExpConic a) :=
  (minExpEpi.equiv a).trans (minExpConic.equiv a)

example : (minExpConic.conicForm a).data.toProblem = minExpConic a :=
  (minExpConic.conicForm a).represents

example : GlobalEquiv (expPlusSq lam) (expPlusSqQuadConic lam) :=
  expPlusSqQuadConic.equiv lam

example : IsQuadConic (expPlusSqQuadConic lam) :=
  expPlusSqQuadConic.isQuadConic lam hlam

example : (expPlusSqQuadConic.quadConicForm lam hlam).data.toProblem =
    expPlusSqQuadConic lam :=
  (expPlusSqQuadConic.quadConicForm lam hlam).represents

example : GlobalEquiv absQuadBound absQuadBoundNLP := absQuadBoundNLP.equiv
example : IsSmoothNLP absQuadBoundNLP := absQuadBoundNLP.isSmoothNLP
example : absQuadBoundNLP.nlpForm.data.toProblem = absQuadBoundNLP :=
  absQuadBoundNLP.nlpForm.represents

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
