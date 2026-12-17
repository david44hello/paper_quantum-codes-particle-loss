/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Tetrahedra.Model
import Mathlib.Tactic

/-! # The two families of translated tetrahedra -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Tetrahedra
open Finset Kirkman GroupDesign

set_option maxHeartbeats 8000000 in
theorem translations_proof : Design group block ∧ ∀ i, (block i).card = 4 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · decide +kernel
  · intro x y ne
    rw [Fintype.existsUnique_iff_card_one]
    revert x y
    decide +kernel
  · decide +kernel

theorem group_sizes_proof : (∀ a, (fiber group a).card = 3) ∧
    (fiber extendedGroup none).card = 6 ∧ ∀ a, (fiber extendedGroup (some a)).card = 3 := by
  decide +kernel

end ParticleLoss.Tetrahedra
