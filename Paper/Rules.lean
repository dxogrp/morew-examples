module

import Morew.Rewrite.Polyhedral
import Morew.Conic.SecondOrder.Repr
import Morew.Conic.Exponential.Repr
import Morew.Conic.PSD.Repr

open Morew

/-!
# Constraint representations

Equivalence checks for epigraph, hypograph, and graph representations.
-/

/-
[MOSEK §2.2.2](https://docs.mosek.com/modeling-cookbook/linear.html#absolute-value).
-/
example (x t : ℝ) : |x| ≤ t ↔ x ≤ t ∧ -x ≤ t := by
  simpa only [Rewrite.absEpigraph, exists_const] using
    Rewrite.absEpigraph.source_iff_exists x t

/-
[MOSEK §3.2.2](https://docs.mosek.com/modeling-cookbook/cqo.html#euclidean-norms).
-/
example {n : Nat} (x : Fin n → ℝ) (t : ℝ) :
    Fn.norm2 x ≤ t ↔ (t, x) ∈ SOC n := by
  simpa only [Conic.SecondOrder.fnNorm2Epigraph,
    Conic.SecondOrder.normEpigraph, exists_const] using
    Conic.SecondOrder.fnNorm2Epigraph.source_iff_exists x t

/-
The quotient epigraph follows from the rotated-cone definition in
[MOSEK §3.1.2](https://docs.mosek.com/modeling-cookbook/cqo.html#rotated-quadratic-cones).
-/
example {n : Nat} (x : Fin n → ℝ) (y t : ℝ) (hy : 0 < y) :
    (∑ i, x i ^ 2) / y ≤ t ↔ (t, y / 2, x) ∈ RSOC n :=
  Conic.SecondOrder.sumSquares_div_le_iff x y t hy

/-
[MOSEK §5.2.1](https://docs.mosek.com/modeling-cookbook/expo.html#exponential),
with the first and third cone coordinates exchanged.
-/
example (x t : ℝ) : Real.exp x ≤ t ↔ (x, 1, t) ∈ EXP := by
  simpa only [Conic.Exponential.expEpigraph, exists_const] using
    Conic.Exponential.expEpigraph.source_iff_exists x t

/-
[MOSEK §5.2.6](https://docs.mosek.com/modeling-cookbook/expo.html#log-sum-exp),
with the same coordinate exchange and a nonempty vector.
-/
example {n : Nat} (hn : 0 < n) (x : Fin n → ℝ) (t : ℝ) :
    Fn.logSumExp x ≤ t ↔
      ∃ u : Fin n → ℝ,
        (∀ i, (x i - t, 1, u i) ∈ EXP) ∧ (∑ i, u i) ≤ 1 :=
  (Conic.Exponential.logSumExpEpigraph hn).source_iff_exists x t

/-
[MOSEK §6.2.2](https://docs.mosek.com/modeling-cookbook/sdo.html#eigenvalue-optimization).
-/
example {n : Nat} (hn : 0 < n)
    (A : {A : Matrix (Fin n) (Fin n) ℝ // A.IsSymm}) (t : ℝ) :
    Fn.lambdaMax A.1 ≤ t ↔
      (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A.1).PosSemidef := by
  simpa only [Conic.Spectral.lambdaMaxEpigraph, exists_const] using
    (Conic.Spectral.lambdaMaxEpigraph hn).source_iff_exists A t

/- The log-hypograph representation. -/
example (x t : ℝ) (hx : 0 < x) :
    t ≤ Real.log x ↔ (t, 1, x) ∈ EXP := by
  simpa only [Conic.Exponential.logHypograph, exists_const] using
    Conic.Exponential.logHypograph.source_iff_exists ⟨x, hx⟩ t

/- The square-root graph on nonnegative inputs. -/
def sqrtGraph :
    GraphRepr (fun x : {x : ℝ // 0 ≤ x} => Real.sqrt x.1) where
  Auxiliary := Unit
  target x y _ := 0 ≤ y ∧ y ^ 2 = x.1
  source_iff_exists x y := by
    simp only [exists_const]
    constructor
    · intro h
      subst y
      exact ⟨Real.sqrt_nonneg _, Real.sq_sqrt x.2⟩
    · rintro ⟨hy, h⟩
      rw [← h, Real.sqrt_sq_eq_abs, abs_of_nonneg hy]

example (x y : ℝ) (hx : 0 ≤ x) :
    y = Real.sqrt x ↔ 0 ≤ y ∧ y ^ 2 = x := by
  simpa only [sqrtGraph, exists_const] using
    sqrtGraph.source_iff_exists ⟨x, hx⟩ y
