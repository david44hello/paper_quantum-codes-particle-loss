/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EqualityClause.Model
public import ParticleLoss.Detection.Statements
import Mathlib.Tactic

/-! # The two branches of the distance-two bound -/
@[expose] public section
noncomputable section

namespace ParticleLoss.EqualityClause
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers ParticleLoss.OneFrame ParticleLoss.Distribution ParticleLoss.Detection
open scoped ComplexConjugate
variable {q N n K j : ℕ}
variable {W : Fin K → Occ q n → ℂ}

theorem split_sum (hn : 2 ≤ n) (f : ℕ → ℝ) :
    ∑ j ∈ range (n+1), f j = f 0 + f 1 + ∑ j ∈ Icc 2 n, f j := by
  have he : range (n+1) = insert 0 (insert 1 (Icc 2 n)) := by
    ext i
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [he,sum_insert (by simp),sum_insert (by simp),add_assoc]

/-- The residual before imposing either branch of the bound. -/
theorem identity (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : 0 < K)
    (h : Corrects (splitLoss q n 1) W) :
    residual W = -W₁ q n n * dimSym q n - (W₁ q n 0 - W₁ q n n) * K := by
  obtain ⟨ha,hs⟩ := mass hq hk h.1
  have he : (∑ j ∈ range (n+1), (W₁ q n j - W₁ q n n) * A W j) =
      (K:ℝ)⁻¹ * A W 1 - W₁ q n n * dimSym q n := by
    simp only [sub_mul,sum_sub_distrib,← Finset.mul_sum,hs,
      ← transform_code hq (by omega : 1 ≤ n)]
    rw [Detection.equality hq (by omega) h,inv_mul_cancel_left₀ (by exact_mod_cast hk.ne' :
      (K:ℝ) ≠ 0)]
  rw [split_sum hn,ha] at he
  rw [residual]
  linear_combination he

theorem first_pos (hq : 2 ≤ q) (hn : 2 ≤ n) : 0 < Okada.first q n := by
  rw [(branches hq hn).2.2]
  have hd := dim_pos (by omega : 1 ≤ q) (n-1)
  positivity

theorem gap (hq : 2 ≤ q) (hn : 2 ≤ n) (W : Fin K → Occ q n → ℂ)
    (h : Okada.second q n < (K:ℝ)) : 0 ≤ residual W := by
  have hd := sub_pos.mpr (decreasing hq (by omega : 1 ≤ n) (by omega : 1 < n) le_rfl)
  rw [Okada.second,one_div] at h
  have ht := one_div_lt_one_div_of_lt (inv_pos.mpr hd) h
  rw [one_div,one_div,inv_inv] at ht
  apply add_nonneg (mul_nonneg (sub_nonneg.mpr ht.le) (Distribution.nonnegative hq (by omega) W))
  refine sum_nonneg fun i hi => ?_
  have le := (mem_Icc.mp hi).2
  exact mul_nonneg (sub_nonneg.mpr ((minimum hq (by omega : 1 ≤ n)).2 i le))
    (Distribution.nonnegative hq le W)

/-- The linear programming bound at every positive code size, also true for size zero. -/
theorem bound (hq : 2 ≤ q) (hn : 2 ≤ n) (h : Corrects (splitLoss q n 1) W) :
    (K:ℝ) ≤ max (Okada.first q n) (Okada.second q n) := by
  by_contra! bad
  have hf := (max_lt_iff.mp bad).1
  have hk : 0 < K := by exact_mod_cast lt_trans (first_pos hq hn) hf
  have he := gap hq hn W (max_lt_iff.mp bad).2
  rw [identity hq hn hk h] at he
  have hd := sub_pos.mpr (decreasing hq (by omega : 1 ≤ n) (by omega : 0 < n) le_rfl)
  rw [Okada.first,div_lt_iff₀ hd,mul_comm (K:ℝ)] at hf
  exact hf.not_ge (sub_nonneg.mp he)

end ParticleLoss.EqualityClause
