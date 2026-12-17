/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Tetrahedra.Translations
import Mathlib.Tactic

/-! # Replacing one family by six parallel classes with an extra point each -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Tetrahedra
open Finset Kirkman GroupDesign

set_option maxHeartbeats 10000000 in
theorem extension_proof : Design extendedGroup extendedBlock ∧ ∀ i, (extendedBlock i).card = 4 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · have noRepeat : ∀ i, ((extendedBlock i).image extendedGroup).card = (extendedBlock i).card := by
      decide +kernel
    intro i x y hx hy he
    exact (card_image_iff.mp (noRepeat i)) hx hy he
  · intro x y ne
    rw [Fintype.existsUnique_iff_card_one]
    revert x y
    decide +kernel
  · decide +kernel

end ParticleLoss.Tetrahedra
