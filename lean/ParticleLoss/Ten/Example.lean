/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Ten.Certificate
import Mathlib.Tactic

/-! # The 21 classes on ten modes -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Ten
open Finset ParticleLoss.Families
variable {q K : ℕ}

set_option maxHeartbeats 4000000 in
/-- Explicit augmented Steiner quadruple system on ten points. -/
theorem resolution : Augmented (classes color) := by
  apply certify
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The 21 classes give a 22-dimensional code with the extra word. -/
theorem ten_modes : Attains 4 (quartic (classes color)) ∧ Optimal 10 4 22 := by
  have h := (quartic_code (by decide : 2 ≤ 10) resolution).1
  exact ⟨h,optimal_of_attains (by decide) (by decide) h⟩

end ParticleLoss.Ten
