/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Resolvent.Model
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Continuous kernel and its scalar integral -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Resolvent
open Finset Matrix MeasureTheory ParticleLoss.Transport
open scoped ComplexConjugate ComplexOrder
variable {A E : Type} [Fintype A] [Fintype E] {d : ℝ}

theorem den_pos {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 < denominator s a b := by
  rcases hs.1.eq_or_lt with h|h
  · simpa [denominator, ← h] using hb
  exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg (sub_nonneg.mpr hs.2) hb.le)

/-- Continuity includes zero arguments and both interval endpoints. -/
theorem continuous (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ContinuousOn (kernel a b) (Set.Icc 0 1) := by
  change ContinuousOn (fun s => kernel a b s) _
  by_cases h : a = 0
  · simp only [kernel, ite_eq_left h]
    exact continuousOn_const
  by_cases e : b = 0
  · simp only [kernel, ite_eq_right h, ite_eq_left e]
    exact continuousOn_const
  simp only [kernel, ite_eq_right h, ite_eq_right e]
  refine ContinuousOn.div (by fun_prop) (by unfold denominator; fun_prop) ?_
  exact fun _ hs => (den_pos (lt_of_le_of_ne ha (Ne.symm h))
    (lt_of_le_of_ne hb (Ne.symm e)) hs).ne'

def primitive (a b s : ℝ) : ℝ := a * Real.log (denominator s a b) - s * (a-b)

theorem primitive_deriv {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (primitive a b) (kernel a b s) s := by
  have hp := den_pos ha hb hs
  have hd : HasDerivAt (fun y => denominator y a b) (a-b) s := by
    simpa only [denominator, id_eq, one_mul, neg_mul, sub_eq_add_neg] using
      (((hasDerivAt_id' s).mul_const a).fun_add
        (((hasDerivAt_id' s).const_sub 1).mul_const b))
  have he : kernel a b s = a * ((a-b)/denominator s a b) - 1 * (a-b) := by
    simp only [kernel, ite_eq_right ha.ne', ite_eq_right hb.ne']
    field_simp
    unfold denominator
    ring
  rw [he]
  exact ((hd.log hp.ne').const_mul a).sub ((hasDerivAt_id' s).mul_const (a-b))

/-- Weighted scalar integral. If b vanishes and a is positive, the
transition weight must vanish. -/
theorem integral (w a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : b = 0 → w * a = 0) :
    (∫ s in (0:ℝ)..1, w * kernel a b s) =
      w * (a * Real.log a - a * Real.log b - a + b) := by
  by_cases hz : a = 0
  · simp [hz,kernel]
  by_cases he : b = 0
  · have hw := (mul_eq_zero.mp (hs he)).resolve_right hz
    simp [hw]
  have hder : ∀ s ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (primitive a b) (kernel a b s) s := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun _ h => primitive_deriv (lt_of_le_of_ne ha (Ne.symm hz))
      (lt_of_le_of_ne hb (Ne.symm he)) h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((continuous a b ha hb).intervalIntegrable_of_Icc zero_le_one)]
  congr 1
  simp only [primitive,denominator, one_mul, zero_mul, sub_zero, sub_self, add_zero, zero_add]
  ring

end ParticleLoss.Resolvent
