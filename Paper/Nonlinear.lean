/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.NLP

/-!
# A smooth nonlinear reformulation

Minimize `(xy - 1)² + t` subject to `|x² - y| ≤ t`. Replace the absolute-value
bound by `x² - y ≤ t` and `-(x² - y) ≤ t`, then certify the polynomial target
as a smooth NLP. The variables and objective are unchanged.

Adapted from Morew's first
[NLP example](https://github.com/dxogrp/morew/blob/f242dd11444609c2d4de895946917bd545ce3854/Examples/GettingStarted/NLP.lean).
-/

@[expose] public section

namespace Paper.Nonlinear

open Morew
noncomputable section

def nonlinear :=
  problem (x y t : ℝ)
    minimize (x * y - 1) ^ 2 + t
    subject to error : |x ^ 2 - y| ≤ t

reformulation smoothConstraints : nonlinear := by
  nlp at error using Rewrite.absEpigraph
  nlp

#printp smoothConstraints

example : GlobalEquiv nonlinear smoothConstraints := smoothConstraints.equiv
example : IsSmoothNLP smoothConstraints := smoothConstraints.isSmoothNLP
example : smoothConstraints.nlpForm.data.toProblem = smoothConstraints :=
  smoothConstraints.nlpForm.represents

example (z : FeasiblePoint smoothConstraints) :
    (smoothConstraints.equiv.backward.map z).val = z.val := rfl

end
end Paper.Nonlinear
