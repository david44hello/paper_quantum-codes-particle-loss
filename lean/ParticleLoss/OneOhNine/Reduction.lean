/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.OneOhNine.Index18
public import ParticleLoss.EightyFive.Statements
import Mathlib.Tactic

/-! # Further near systems by translation -/
@[expose] public section
noncomputable section

namespace ParticleLoss.OneOhNine
open Finset Hanani HananiGlue HananiDevelopment
theorem systems_proof : ∀ i ∈ covered, H i := by
  intro i hi
  simp only [covered,mem_insert,mem_singleton] at hi
  subst i
  simpa [H] using HananiDevelopment.resolution check18_proof

theorem reduction_proof : ExistenceInput ↔ ∀ i ∈ remaining, H i := by
  have eq : EightyFive.remaining = covered ∪ remaining := by decide +kernel
  rw [EightyFive.reduction,eq]
  constructor
  · exact fun h i hi => h i (mem_union_right _ hi)
  · intro h i hi
    exact (mem_union.mp hi).elim (systems_proof i) (h i)

end ParticleLoss.OneOhNine
