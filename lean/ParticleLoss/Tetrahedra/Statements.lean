/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Tetrahedra.Systems

@[expose] public section
noncomputable section

namespace ParticleLoss.Tetrahedra
open Finset Kirkman GroupDesign

theorem translations : Design group block ∧ ∀ i, (block i).card = 4 := by
  exact translations_proof

theorem extension : Design extendedGroup extendedBlock ∧ ∀ i, (extendedBlock i).card = 4 := by
  exact extension_proof

theorem group_sizes : (∀ a, (fiber group a).card = 3) ∧
    (fiber extendedGroup none).card = 6 ∧ ∀ a, (fiber extendedGroup (some a)).card = 3 := by
  exact group_sizes_proof

/-- Direct capping on 27 and 33 points. -/
theorem capped : K 9 ∧ K 11 := by
  exact capped_proof

/-- Tripling the points of the smaller system before capping. -/
theorem tripled : K 27 := by
  exact tripled_proof

end ParticleLoss.Tetrahedra
