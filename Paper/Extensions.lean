/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.Conic
public import Morew.Reformulation.NLP

/-!
# Supplying and registering certificates

These examples construct the public certificates used by reformulation commands.
They adapt Morew's custom-rule and objective-certificate examples and its explicit
bound-context and substitution-registry examples. No library extension is needed.
-/

@[expose] public section

namespace Paper.Extensions

open Morew Real
noncomputable section

namespace Rules

-- An exact epigraph with no auxiliary optimization variable.
def absoluteDeviation (center x : ℝ) : ℝ := |x - center|

@[morew_conic, morew_nlp]
def absoluteDeviationEpigraph (center : ℝ) :
    EpigraphRepr (absoluteDeviation center) where
  Auxiliary := Unit
  target x t _ := x - center ≤ t ∧ -(x - center) ≤ t
  source_iff_exists x t := Rewrite.absEpigraph.source_iff_exists (x - center) t

example (center x t : ℝ) :
    absoluteDeviation center x ≤ t ↔ x - center ≤ t ∧ -(x - center) ≤ t := by
  simpa only [absoluteDeviationEpigraph, exists_const] using
    (absoluteDeviationEpigraph center).source_iff_exists x t

-- Apply a representation to input and bound expressions on a decision space.
def deviationConstraint (center : ℝ) :
    ConstraintRepr (fun p : ℝ × ℝ => absoluteDeviation center p.1 ≤ p.2) :=
  (absoluteDeviationEpigraph center).toConstraintRepr Prod.fst Prod.snd

-- The summands share the scalar decision x; each gets its own upper bound.
def sumDeviationEpigraph {n : Nat} (centers : Fin n → ℝ) :
    EpigraphRepr (fun x => ∑ i, absoluteDeviation (centers i) x) :=
  EpigraphRepr.sum (fun i => absoluteDeviationEpigraph (centers i))

def fitting (center : ℝ) :=
  problem (x t : ℝ)
    minimize t
    subject to deviation : absoluteDeviation center x ≤ t

variable (center : ℝ)

reformulation automatic : (fitting center) := by
  conic

reformulation selected : (fitting center) := by
  conic at deviation using absoluteDeviationEpigraph
  conic

reformulation smooth : (fitting center) := by
  nlp

example : GlobalEquiv (fitting center) (selected center) := selected.equiv center
example : (automatic.conicForm center).data.toProblem = automatic center :=
  (automatic.conicForm center).represents
example : (smooth.nlpForm center).data.toProblem = smooth center :=
  (smooth.nlpForm center).represents

-- A nonsmooth function can have a graph defined by smooth constraints.
@[morew_nlp]
def absoluteGraph : GraphRepr (fun x : ℝ => |x|) where
  Auxiliary := Unit
  target x y _ := 0 ≤ y ∧ y ^ 2 = x ^ 2
  source_iff_exists x y := by
    simp only [exists_const]
    constructor
    · rintro rfl
      exact ⟨abs_nonneg x, sq_abs x⟩
    · rintro ⟨hy, hsq⟩
      simpa only [abs_of_nonneg hy] using (sq_eq_sq_iff_abs_eq_abs y x).mp hsq

def graphModel :=
  problem (x y : ℝ)
    minimize y
    subject to graph : y = |x|

reformulation graphNLP : graphModel := by
  nlp at graph using absoluteGraph
  nlp

example : GlobalEquiv graphModel graphNLP := graphNLP.equiv
example : graphNLP.nlpForm.data.toProblem = graphNLP := graphNLP.nlpForm.represents

-- The subtype states the rule's domain; the replacement introduces a witness.
def positiveLogEpigraph : EpigraphRepr (fun x : {x : ℝ // 0 < x} => log x.1) where
  Auxiliary := ℝ
  target x t u := x.1 = exp u ∧ u ≤ t
  source_iff_exists x t := by
    constructor
    · intro h
      exact ⟨log x.1, (exp_log x.2).symm, h⟩
    · rintro ⟨u, hx, hu⟩
      simpa only [hx, log_exp] using hu

def logarithmicBound :=
  problem (x t : ℝ)
    minimize t
    subject to
      positive : 1 ≤ x
      bound : log x ≤ t

reformulation logarithmicNLP : logarithmicBound := by
  nlp at bound using positiveLogEpigraph
  nlp

example : GlobalEquiv logarithmicBound logarithmicNLP := logarithmicNLP.equiv
example : logarithmicNLP.nlpForm.data.toProblem = logarithmicNLP :=
  logarithmicNLP.nlpForm.represents

end Rules

namespace Substitution

-- The offset may depend on all coordinates retained by the substitution.
def shift (c u : ℝ) : ℝ := u + c

@[morew_substitute]
def shiftRule {R : Type*} (c : R → ℝ) :
    CoordinateParameterization (fun r u => shift (c r) u) where
  range _ _ := True
  preimage r x := x.1 - c r
  rightInverse _ _ := sub_add_cancel _ _

def source :=
  problem (c x : ℝ)
    minimize (x - c) ^ 2
    subject to lower : 0 ≤ c

reformulation automatic : source := by
  substitute x := shift c u

reformulation selected : source := by
  substitute x := shift c u via shiftRule

example : GlobalEquiv source automatic := automatic.equiv
example : GlobalEquiv source selected := selected.equiv
example (p : FeasiblePoint selected) :
    (selected.equiv.backward.map p).val = (p.val.1, shift p.val.1 p.val.2) := rfl

-- Local and scoped attributes limit where automatic selection sees a rule.
def localShift (c u : ℝ) : ℝ := u + c

def localRule {R : Type*} (c : R → ℝ) :
    CoordinateParameterization (fun r u => localShift (c r) u) := shiftRule c

section
attribute [local morew_substitute] localRule

reformulation locallyRegistered : source := by
  substitute x := localShift c u
end

namespace Scoped

def scopedShift (c u : ℝ) : ℝ := u + c

def rule {R : Type*} (c : R → ℝ) :
    CoordinateParameterization (fun r u => scopedShift (c r) u) := shiftRule c

attribute [scoped morew_substitute] rule
end Scoped

section
open scoped Scoped

reformulation scopedRegistration : source := by
  substitute x := Scoped.scopedShift c u
end

end Substitution

namespace Bounds

-- A representation of x² ≤ t does not by itself justify a weighted objective lift.
def weighted :=
  problem (weight x : ℝ)
    let loss := x ^ 2
    minimize weight * loss
    subject to nonneg : 0 ≤ weight

theorem weightedContext : ObjectiveEpigraphContext weighted
    (fun p => p.2 ^ 2) (fun p t => p.1 * t) where
  atValue _ := rfl
  backward _ feasible _ bound := mul_le_mul_of_nonneg_left bound feasible

reformulation weightedSplit : weighted := by
  epigraph t at loss as lossBound using weightedContext

example : GlobalEquiv weighted weightedSplit := weightedSplit.equiv

-- Here the retained constraint supplies the sign needed to recover the budget.
def weightedConstraint :=
  problem (weight x : ℝ)
    minimize x
    subject to
      nonneg : 0 ≤ weight
      budget : weight * |x| ≤ 10

theorem weightedConstraintContext : ConstraintBoundContext
    (fun p : ℝ × ℝ => 0 ≤ p.1) (fun p => p.1 * |p.2| ≤ 10)
    (fun p => |p.2|) (fun p t => p.1 * t ≤ 10) .upper where
  atValue _ := Iff.rfl
  backward _ retained _ bound target :=
    (mul_le_mul_of_nonneg_left bound retained).trans target

reformulation weightedConstraintSplit : weightedConstraint := by
  epigraph t at (|x|) in budget as absBound using weightedConstraintContext

example : GlobalEquiv weightedConstraint weightedConstraintSplit :=
  weightedConstraintSplit.equiv

end Bounds

namespace Objectives

-- Explicit objective certificates use equalities for an otherwise arbitrary f.
def affineProblem (f : ℝ → ℝ) :=
  problem (x : ℝ)
    minimize f x
    subject to
      lower : 0 ≤ x
      upper : x ≤ 1

def affineCertificate (f : ℝ → ℝ) (a b : ℝ) (hf : ∀ x, f x = a * x + b) :
    Affine.Certified f where
  map := a • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ b
  correct x := (hf x).symm

section
variable (f : ℝ → ℝ) (a b : ℝ) (hf : ∀ x, f x = a * x + b)

reformulation affineConic : (affineProblem f) := by
  conic using affineCertificate f a b hf

example : GlobalEquiv (affineProblem f) (affineConic f) := affineConic.equiv f
example : (affineConic.conicForm f a b hf).data.toProblem = affineConic f :=
  (affineConic.conicForm f a b hf).represents
end

-- Q(x) = x², a(x) = -2cx + c²; curvature is certified separately from equality.
def squareCertificate (c : ℝ) : QuadConic.CertifiedMin (fun x : ℝ => (x - c) ^ 2) where
  quadratic := QuadraticMap.sq (R := ℝ)
  affine := (-2 * c) • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (c ^ 2)
  correct x := by
    change x * x + (-2 * c * x + c ^ 2) = (x - c) ^ 2
    ring
  curvature x := mul_self_nonneg x

def negativeSquareCertificate (c : ℝ) :
    QuadConic.CertifiedMax (fun x : ℝ => -((x - c) ^ 2)) where
  toCertifiedExpr := (squareCertificate c).toCertifiedExpr.neg
  curvature x := neg_nonpos.mpr ((squareCertificate c).curvature x)

def minimum (c : ℝ) := problem (x : ℝ) minimize (x - c) ^ 2

def maximum (c : ℝ) := problem (x : ℝ) maximize -((x - c) ^ 2)

variable (c : ℝ)

reformulation quadraticMinimum : (minimum c) := by
  qconic using squareCertificate c

reformulation quadraticMaximum : (maximum c) := by
  qconic using negativeSquareCertificate c

example : GlobalEquiv (minimum c) (quadraticMinimum c) := quadraticMinimum.equiv c
example : (quadraticMinimum.quadConicForm c).data.toProblem = quadraticMinimum c :=
  (quadraticMinimum.quadConicForm c).represents
example : GlobalEquiv (maximum c) (quadraticMaximum c) := quadraticMaximum.equiv c
example : (quadraticMaximum.quadConicForm c).data.toProblem = quadraticMaximum c :=
  (quadraticMaximum.quadConicForm c).represents

end Objectives
end
end Paper.Extensions
