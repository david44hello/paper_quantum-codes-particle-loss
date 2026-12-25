/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Resolvent.Square
public import ParticleLoss.Resolvent.Integral
import Mathlib.Tactic

/-! # Integration over the two finite spectra -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Resolvent
open Finset Matrix MeasureTheory ParticleLoss.Transport
open scoped ComplexConjugate ComplexOrder
variable {A E : Type} [Fintype A] [Fintype E] {d : ℝ}

theorem row_continuous (w : E → A → ℝ) (a : A → ℝ) (b : E → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (j : E) :
    ContinuousOn (fun s => ∑ i, w j i * kernel (a i) (b j) s) (Set.Icc 0 1) :=
  continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.mul (Resolvent.continuous (a i) (b j) (ha i) (hb j))

/-- Integrability of the weighted sum for any finite spectra. -/
theorem integrable (w : E → A → ℝ) (a : A → ℝ) (b : E → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    IntervalIntegrable (total w a b) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  exact continuousOn_finsetSum _ fun j _ => row_continuous w a b ha hb j

theorem row_integral (w : E → A → ℝ) (a : A → ℝ) (b : E → ℝ) (hw : Moves w d a b)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (j : E) :
    (∫ s in (0:ℝ)..1, ∑ i, w j i * kernel (a i) (b j) s) =
      (∑ i, w j i * (a i * Real.log (a i) - a i)) -
      b j * Real.log (b j) + d * b j := by
  have hi (i : A) (_ : i ∈ univ) :
      IntervalIntegrable (fun s => w j i * kernel (a i) (b j) s) volume 0 1 :=
    ((Resolvent.continuous _ _ (ha i) (hb j)).intervalIntegrable_of_Icc zero_le_one).const_mul _
  rw [intervalIntegral.integral_finsetSum (f := fun i s => w j i * kernel (a i) (b j) s) hi]
  have term (i : A) :
      (∫ s in (0:ℝ)..1, w j i * kernel (a i) (b j) s) =
        w j i * (a i * Real.log (a i) - a i) - w j i * a i * Real.log (b j) + w j i * b j := by
    rw [Resolvent.integral _ _ _ (ha i) (hb j) (support w a b hw ha j i)]
    ring
  simp only [term, sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul, hw.send, hw.rows]

/-- The integral recovers minus the entropy difference up to the affine
term d−1 for probability spectra. -/
theorem entropy_integral (w : E → A → ℝ) (a : A → ℝ) (b : E → ℝ) (hw : Moves w d a b)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (ha1 : ∑ i, a i = 1) (hb1 : ∑ j, b j = 1) :
    (∫ s in (0:ℝ)..1, total w a b s) =
      d - 1 - ((∑ i, Real.negMulLog (a i)) - ∑ j, Real.negMulLog (b j)) := by
  have hi (j : E) (_ : j ∈ univ) :
      IntervalIntegrable (fun s => ∑ i, w j i * kernel (a i) (b j) s) volume 0 1 :=
    (row_continuous w a b ha hb j).intervalIntegrable_of_Icc zero_le_one
  unfold total
  rw [intervalIntegral.integral_finsetSum
    (f := fun j s => ∑ i, w j i * kernel (a i) (b j) s) hi]
  simp only [row_integral w a b hw ha hb, sum_add_distrib, sum_sub_distrib]
  rw [sum_comm, ← Finset.mul_sum, hb1]
  simp only [← Finset.sum_mul, hw.columns, one_mul, sum_sub_distrib, ha1,
    Real.negMulLog_eq_neg, sum_neg_distrib]
  ring

end ParticleLoss.Resolvent
