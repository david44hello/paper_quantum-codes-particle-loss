/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Fourteen.Model
public import ParticleLoss.FourDesigns.Statements
import Mathlib.Tactic

/-! # Kernel verification at fourteen modes -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Fourteen
open Finset ParticleLoss.Families ParticleLoss.FourDesigns

set_option maxHeartbeats 8000000 in
theorem resolution : Augmented (Ten.classes color) := by
  apply Ten.certify
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Explicit augmented design and the 40-dimensional bosonic code. -/
theorem seed : Augmented (Ten.classes color) ∧ Attains 4 (quartic (Ten.classes color)) ∧
    Optimal 14 4 40 := by
  have h := (quartic_code (by decide : 2 ≤ 14) resolution).1
  exact ⟨resolution,h,optimal_of_attains (by decide) (by decide) h⟩

/-- All doublings, with ordinary resolutions and both square-free
sector codes starting at 28. -/
theorem family (g : ℕ) :
    Aug (14*2^g) ∧ Optimal (14*2^g) 4 (((14*2^g)+1)*((14*2^g)+2)/6) ∧
    Ordinary (14*2^(g+1)) ∧ AllCodes (14*2^(g+1)) := by
  exact FourDesigns.iterate (by decide) (by decide) ⟨39,_,resolution⟩ g

end ParticleLoss.Fourteen
