/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module
public import ParticleLoss.TwoMode.Decoder
import Mathlib.Tactic

/-! # Explicit saturated codes in two modes -/
@[expose] public section
noncomputable section
namespace ParticleLoss.TwoMode
open Finset
open scoped ComplexConjugate

private theorem scale_sq (m : ℕ) : scale m ^ 2 = (m : ℂ)⁻¹ := by
  unfold scale
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

private theorem scale_conj (m : ℕ) : conj (scale m) = scale m := by
  simp [scale]

private theorem two_flat : Flat 2 codeTwo half := by
  intro k l b d
  fin_cases k
  fin_cases l
  cases b <;> cases d <;>
    norm_num [half, pair, slice, codeTwo, sum_range_succ, weight, Nat.choose, scale_conj] <;>
    ring_nf <;> norm_num [scale_sq]

private theorem four_flat : Flat 4 codeFour half := by
  intro k l b d
  fin_cases k <;> fin_cases l <;> cases b <;> cases d <;>
    norm_num [half, pair, slice, codeFour, sum_range_succ, weight, Nat.choose, scale_conj] <;>
    ring_nf <;> norm_num [scale_sq]

private theorem six_flat : Flat 6 codeSix half := by
  intro k l b d
  fin_cases k <;> fin_cases l <;> cases b <;> cases d <;>
    norm_num [half, pair, slice, codeSix, sum_range_succ, weight, Nat.choose, scale_conj,
      show conj (2 : ℂ) = 2 from map_ofNat _ _] <;>
    ring_nf <;> norm_num [scale_sq]

theorem examples : Corrects 2 codeTwo ∧ Corrects 4 codeFour ∧ Corrects 6 codeSix := by
  refine ⟨recover_uniform (n := 0) rfl two_flat ?_,
    recover_uniform (n := 2) rfl four_flat ?_,
    recover_uniform (n := 4) rfl six_flat ?_⟩
  · intro k i hi
    simp [codeTwo, show i ≠ 1 by omega]
  · intro k i hi
    simp [codeFour, show i ≠ 0 by omega, show i ≠ 4 by omega, show i ≠ 2 by omega]
  · intro k i hi
    simp [codeSix, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 3 by omega,
      show i ≠ 5 by omega, show i ≠ 6 by omega]

end ParticleLoss.TwoMode
