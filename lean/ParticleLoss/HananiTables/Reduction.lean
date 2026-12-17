/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiTables.Index29
public import ParticleLoss.HananiCodes.Statements
import Mathlib.Tactic

/-! # Near systems from the seven verified classes -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HananiTables
open Finset Hanani HananiGlue HananiDevelopment
theorem systems_proof : ∀ i ∈ covered, H i := by
  intro i hi
  simp only [covered,mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [H] using HananiDevelopment.resolution check4_proof
  · simpa [H] using HananiDevelopment.resolution check6_proof
  · simpa [H] using HananiDevelopment.resolution check10_proof
  · simpa [H] using HananiDevelopment.resolution check11_proof
  · simpa [H] using HananiDevelopment.resolution check13_proof
  · simpa [H] using HananiDevelopment.resolution check17_proof
  · simpa [H] using HananiDevelopment.resolution check29_proof

theorem reduction_proof : ExistenceInput ↔ ∀ i ∈ remaining, H i := by
  have eq : FortyThree.remaining = covered ∪ remaining := by decide +kernel
  rw [FortyThree.reduction,eq]
  constructor
  · exact fun h i hi => h i (mem_union_right _ hi)
  · intro h i hi
    exact (mem_union.mp hi).elim (systems_proof i) (h i)

end ParticleLoss.HananiTables
