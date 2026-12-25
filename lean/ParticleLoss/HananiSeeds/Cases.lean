/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiSeeds.Nine
public import ParticleLoss.HananiDevelopment.Statements
public import ParticleLoss.HananiTrim.Statements
import Mathlib.Tactic

/-! # Removing two odd indices -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HananiSeeds
open Finset Hanani HananiGlue HananiDevelopment
theorem systems_proof : H 5 ∧ H 9 := by
  constructor
  · simpa [H] using resolution five_proof
  · simpa [H] using resolution nine_proof

theorem reduction_proof : ExistenceInput ↔ ∀ i ∈ remaining, H i := by
  rw [HananiTrim.reduction]
  constructor
  · exact fun h i hi => h i (mem_of_mem_erase (mem_of_mem_erase hi))
  · intro h i hi
    by_cases e : i = 5
    · subst i
      exact systems_proof.1
    by_cases f : i = 9
    · subst i
      exact systems_proof.2
    exact h i (mem_erase.mpr ⟨f,mem_erase.mpr ⟨e,hi⟩⟩)

end ParticleLoss.HananiSeeds
