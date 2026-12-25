/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Spin.Subspace
public import ParticleLoss.Spin.Decoder
public import ParticleLoss.Spin.Nine
import Mathlib.Tactic

/-! # Zero mean spin and odd-particle floor attainment -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Spin
open Finset ParticleLoss.TwoMode
open scoped ComplexConjugate
variable {N K n : ℕ}

/-- Nine particles attain the rounded bound. Equality before rounding
is impossible for this odd particle count. -/
theorem nine_floor : TwoMode.Corrects 9 codeNine ∧ Anticoherent 9 codeNine ∧
    (∀ J, ∀ D : Encoder J, TwoMode.Corrects 9 D → J ≤ 4) ∧ 9/2 = (4:ℕ) ∧ ¬ Perfect 9 := by
  have recov := half_recovery (by decide : 2 ≤ 9) (by decide : 0 < 4) nine_flat nine_support
  refine ⟨recov,(spin_iff_flat (by decide) recov.1).mpr nine_flat,?_,rfl,?_⟩
  · intro J D h
    have := one_loss_bound (by decide) h
    omega
  · rw [perfect_iff (by decide : 2 ≤ 9)]
    decide

end ParticleLoss.Spin
