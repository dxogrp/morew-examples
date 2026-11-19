/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.Conic
public import Morew.Reformulation.NLP

/-!
# Small examples for the user guide

These examples isolate modeling, transformation commands, and uses of the
generated certificates. The applications in the other modules combine them.
The constraint and substitution examples adapt Morew's public teaching examples.
-/

@[expose] public section

namespace Paper.Guide

open Morew Real
noncomputable section

/-! ## A scalar model and its guarantees -/

def simple (a : ℝ) :=
  problem (x : ℝ)
    let cost := exp x
    minimize cost
    subject to lower : a ≤ x

variable (a : ℝ)

reformulation conicSimple : (simple a) := by
  epigraph t at cost as bound
  conic

#printp conicSimple

example : GlobalEquiv (simple a) (conicSimple a) := conicSimple.equiv a
example : IsConic (conicSimple a) := conicSimple.isConic a
example : (conicSimple.conicForm a).data.toProblem = conicSimple a :=
  (conicSimple.conicForm a).represents

example (z : FeasiblePoint (conicSimple a)) :
    ((conicSimple.equiv a).backward.map z).val = z.val.1 := rfl

-- A script may stop at an intermediate problem and give the certificate an alias.
reformulation bounded : (simple a) certificate simpleEquivBounded := by
  epigraph t as bound

reformulation conicBounded : (bounded a) := by
  conic

example : GlobalEquiv (simple a) (conicBounded a) :=
  (simpleEquivBounded a).trans (conicBounded.equiv a)

-- Prove an optimum of the epigraph, then recover an optimum of the source.
theorem simple_optimum : (simple a).IsGlobalOptimum ⟨a, le_rfl⟩ := by
  let z : FeasiblePoint (bounded a) := ⟨(a, exp a), by
    change a ≤ a ∧ exp a ≤ exp a
    exact ⟨le_rfl, le_rfl⟩⟩
  have hz : (bounded a).IsGlobalOptimum z := by
    intro y
    change exp a ≤ y.val.2
    exact (exp_le_exp.mpr y.property.1).trans y.property.2
  exact (bounded.equiv a).map_isGlobalOptimum_backward hz

example : (simple a).HasFeasiblePoint ↔ (conicSimple a).HasFeasiblePoint :=
  (conicSimple.equiv a).hasFeasiblePoint_iff

example : (simple a).HasGlobalOptimum ↔ (conicSimple a).HasGlobalOptimum :=
  (conicSimple.equiv a).hasGlobalOptimum_iff

example (b : ℝ) :
    (simple a).IsObjectiveLowerBound b ↔ (conicSimple a).IsObjectiveLowerBound b :=
  (conicSimple.equiv a).isObjectiveLowerBound_iff b

example : (simple a).IsUnbounded ↔ (conicSimple a).IsUnbounded :=
  (conicSimple.equiv a).isUnbounded_iff

-- The mathematical transformation is also available without the script language.
example : GlobalEquiv (simple a) (simple a).epigraph :=
  epigraphEquiv (simple a)

/-! ## Bounds on selected expressions -/

def budgeted :=
  problem (x y : ℝ)
    let magnitude := |x|
    minimize x ^ 2 + y
    subject to budget : magnitude + y ^ 2 ≤ 10

reformulation budgetedConic : budgeted := by
  epigraph t at (x ^ 2) as objectiveBound
  epigraph r at magnitude in budget as magnitudeBound
  epigraph s at (y ^ 2) in budget as squareBound
  conic

#printp budgetedConic
example : GlobalEquiv budgeted budgetedConic := budgetedConic.equiv
example : IsConic budgetedConic := budgetedConic.isConic

/-! ## Derived constraints, maximization, and constraint removal -/

def logarithmic :=
  problem (y x : ℝ)
    let score := log x
    maximize score
    subject to
      lower : 1 ≤ y
      ordered : y ≤ x

theorem marginOfFeasible :
    ∀ point, logarithmic.feasible point → 1 ≤ point.2 := by
  intro point hp
  exact hp.1.trans hp.2

reformulation logarithmicConic : logarithmic := by
  derive margin : 1 ≤ x using marginOfFeasible
  hypograph t as logarithmBound
  conic

-- The named selector lifts the same objective expression explicitly.
reformulation selectedHypograph : logarithmic := by
  derive margin : 1 ≤ x using marginOfFeasible
  hypograph t at score as logarithmBound
  conic

example : GlobalEquiv logarithmic logarithmicConic := logarithmicConic.equiv
example : IsConic logarithmicConic := logarithmicConic.isConic
example : GlobalEquiv logarithmic selectedHypograph := selectedHypograph.equiv

def interval :=
  problem (x : ℝ)
    minimize x
    subject to
      lower : -1 ≤ x
      upper : x ≤ 1

reformulation intervalNLP : interval := by
  derive absoluteBound : |x| ≤ 1 using (by
    intro point hp
    exact abs_le.mpr hp)
  nlp at absoluteBound
  rename absoluteBound_nlp_1 to duplicateUpper
  remove at duplicateUpper
  remove at absoluteBound_nlp_2 using (by
    intro point retained
    exact neg_le.mpr retained.1)
  nlp

#printp intervalNLP
example : GlobalEquiv interval intervalNLP := intervalNLP.equiv
example : IsSmoothNLP intervalNLP := intervalNLP.isSmoothNLP
example : intervalNLP.nlpForm.data.toProblem = intervalNLP := intervalNLP.nlpForm.represents
example (x : ℝ) : intervalNLP.feasible x ↔ -1 ≤ x ∧ x ≤ 1 := Iff.rfl

/-! ## Coordinate coverage and choice of representatives -/

def nonnegative :=
  problem (x : ℝ)
    minimize (x - 4) ^ 2
    subject to nonneg : 0 ≤ x

reformulation squared : nonnegative := by
  substitute x := u ^ 2
  nlp

reformulation selectedSquare : nonnegative := by
  substitute x := u ^ 2 via Substitution.square

def squareCoverage : FeasibleSurjection nonnegative (fun u : ℝ => u ^ 2) where
  preimage point := sqrt point.val
  rightInverse point := sq_sqrt point.property

reformulation suppliedSquare : nonnegative := by
  substitute x := u ^ 2 using squareCoverage

-- Coverage needs only a right inverse on feasible points, not injectivity.
example : GlobalEquiv nonnegative squared := squared.equiv
example : GlobalEquiv nonnegative selectedSquare := selectedSquare.equiv
example : GlobalEquiv nonnegative suppliedSquare := suppliedSquare.equiv
example (u : FeasiblePoint squared) :
    (squared.equiv.backward.map u).val = u.val ^ 2 := rfl

-- Select the nonnegative representative using the chosen square-root preimage.
reformulation principalCoordinates : nonnegative := by
  substitute x := u ^ 2
  restrict branch : 0 ≤ u using
    squareCoverage.restrictionImprovement (fun u => 0 ≤ u)
      (fun point => sqrt_nonneg point.val)

#printp principalCoordinates
example : GlobalEquiv nonnegative principalCoordinates := principalCoordinates.equiv
example (u : ℝ) (hu : principalCoordinates.feasible u) : sqrt (u ^ 2) = u :=
  sqrt_sq hu

-- A restriction can improve the objective while changing the represented point.
def maximum :=
  problem (x : ℝ)
    maximize x
    subject to
      lower : -1 ≤ x
      upper : x ≤ 1

def absoluteRepair : GlobalImprovement maximum
    (maximum.addConstraint (fun x => 0 ≤ x)) where
  map point := ⟨|point.val|,
    ⟨⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (abs_nonneg _), abs_le.mpr point.property⟩,
      abs_nonneg _⟩⟩
  objective_le point := le_abs_self point.val

reformulation nonnegativeMaximum : maximum := by
  restrict nonneg : 0 ≤ x using absoluteRepair

example : GlobalEquiv maximum nonnegativeMaximum := nonnegativeMaximum.equiv

end
end Paper.Guide
