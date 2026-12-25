/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Transport.Model
public import ParticleLoss.Entropy.Statements
import Mathlib.Tactic

/-! # Row normalization and the scalar entropy bound -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Transport
open Finset Matrix ParticleLoss.Bound ParticleLoss.Spectral ParticleLoss.Entropy
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} {K : ℕ}
variable [Fintype A] [Fintype E] [Fintype J] [DecidableEq A] [DecidableEq E]
variable {V : Split I A E} {R : J → Matrix E A ℂ} {d : ℝ}

omit [DecidableEq A] [DecidableEq E] in
theorem one_row (w : E → A → ℝ) (a : A → ℝ) (b : E → ℝ)
    (hw : Moves w d a b) (hd : 0 < d) (ha : ∀ i, 0 ≤ a i) (j : E) :
    (∑ i, w j i * Real.negMulLog (a i)) ≤ Real.negMulLog (b j) + b j * Real.log d := by
  have hn (i : A) (_ : i ∈ univ) : 0 ≤ w j i / d := div_nonneg (hw.nonneg j i) hd.le
  have h1 : ∑ i, w j i / d = 1 := by rw [← Finset.sum_div, hw.rows, div_self hd.ne']
  have h := Real.concaveOn_negMulLog.le_map_sum (p := a) hn h1 (fun i _ => ha i)
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div, hw.send] at h
  rw [← scalar_log _ d hd.ne', mul_comm d]
  exact (div_le_iff₀ hd).mp h

omit [DecidableEq A] [DecidableEq E] in
/-- The scalar entropy inequality holds for zero coordinates as well. -/
theorem classical_bound (w : E → A → ℝ) (a : A → ℝ) (b : E → ℝ)
    (hw : Moves w d a b) (hd : 0 < d) (ha : ∀ i, 0 ≤ a i) (hb : ∑ j, b j = 1) :
    (∑ i, Real.negMulLog (a i)) - (∑ j, Real.negMulLog (b j)) ≤ Real.log d := by
  have h := sum_le_sum (s := univ) (fun j _ => one_row w a b hw hd ha j)
  rw [sum_comm, sum_add_distrib, ← Finset.sum_mul, hb, one_mul] at h
  simp only [← Finset.sum_mul, hw.columns, one_mul] at h
  exact sub_le_iff_le_add'.mpr h

end ParticleLoss.Transport
