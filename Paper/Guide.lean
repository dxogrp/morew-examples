/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.Conic
public import Morew.Reformulation.NLP

/-!
# Modeling and verified transformations

The examples in Section 2 of the paper: state a problem, introduce an objective
bound, transfer an optimality proof, obtain a conic target, and supply a
reusable representation rule.
-/

@[expose] public section

namespace Paper.Guide

open Morew
noncomputable section

-- State the source problem.
def simple (a : ℝ) :=
  problem (x : ℝ)
    let cost := Real.exp x
    minimize cost
    subject to lower : a ≤ x

variable (a : ℝ)

-- Introduce an upper bound on the objective.
reformulation bounded : (simple a) := by
  epigraph t as bound

#printp bounded

-- Introduce bounds using named terms and explicit expressions.
def composite (lam : ℝ) :=
  problem (x : ℝ)
    let cost := Real.exp x
    minimize cost + lam * x ^ 2

variable (lam : ℝ) (hlam : 0 ≤ lam)

reformulation boundedCost : (composite lam) := by
  epigraph t at cost as expBound
  epigraph s at (x ^ 2) as squareBound

#printp boundedCost

-- Prove an optimum of the epigraph and recover the source optimum.
theorem simple_optimum : (simple a).IsGlobalOptimum ⟨a, le_rfl⟩ := by
  let z : FeasiblePoint (bounded a) := ⟨(a, Real.exp a), by
    change a ≤ a ∧ Real.exp a ≤ Real.exp a
    exact ⟨le_rfl, le_rfl⟩⟩
  have hz : (bounded a).IsGlobalOptimum z := by
    intro y
    change Real.exp a ≤ y.val.2
    exact (Real.exp_le_exp.mpr y.property.1).trans y.property.2
  exact (bounded.equiv a).map_isGlobalOptimum_backward hz

example (z : FeasiblePoint (bounded a)) :
    ((bounded.equiv a).backward.map z).val = z.val.1 := rfl

-- Certify the conic target and compose the two equivalences.
reformulation conicBounded : (bounded a) := by
  conic

example : GlobalEquiv (simple a) (conicBounded a) :=
  (bounded.equiv a).trans (conicBounded.equiv a)

#printp conicBounded

example : IsConic (conicBounded a) := conicBounded.isConic a

example : (conicBounded.conicForm a).data.toProblem = conicBounded a :=
  (conicBounded.conicForm a).represents

/-! ## Reusing and extending rewriting rules -/

namespace Rules

-- Represent the absolute-deviation bound by two affine inequalities.
def absoluteDeviation (center x : ℝ) : ℝ := |x - center|

@[morew_conic, morew_nlp]
def absoluteDeviationEpigraph (center : ℝ) :
    EpigraphRepr (absoluteDeviation center) where
  Auxiliary := Unit
  target x t _ := x - center ≤ t ∧ -(x - center) ≤ t
  source_iff_exists x t := Rewrite.absEpigraph.source_iff_exists (x - center) t

-- Apply the representation explicitly within a reformulation.
def fitting (center : ℝ) :=
  problem (x t : ℝ)
    minimize t
    subject to deviation : absoluteDeviation center x ≤ t

variable (center : ℝ)

reformulation selected : (fitting center) := by
  conic at deviation using absoluteDeviationEpigraph
  conic

-- Use the same certificate as a mathematical theorem.
example (center x t : ℝ) :
    absoluteDeviation center x ≤ t ↔ x - center ≤ t ∧ -(x - center) ≤ t := by
  simpa only [absoluteDeviationEpigraph, exists_const] using
    (absoluteDeviationEpigraph center).source_iff_exists x t

-- Registration also makes the rule available to automatic selection.
reformulation automatic : (fitting center) := by
  conic

example : GlobalEquiv (fitting center) (selected center) := selected.equiv center

example : (automatic.conicForm center).data.toProblem = automatic center :=
  (automatic.conicForm center).represents

end Rules

end
end Paper.Guide
