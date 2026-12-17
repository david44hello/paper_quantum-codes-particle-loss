/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FortyThree.Model
public import ParticleLoss.HananiSeeds.Statements
public import ParticleLoss.Families.Consequences
import Mathlib.Tactic

/-! # The cyclic resolution and decoder on 43 modes -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FortyThree
open Finset Hanani HananiGlue HananiDevelopment
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem seven_proof : Valid first7 (HananiSeeds.residual 7) := by
  constructor
  · decide +kernel
  · unfold triples
    decide +kernel
  · unfold triples
    decide +kernel
  · intro i
    rw [Fintype.existsUnique_iff_card_one]
    revert i
    decide +kernel
  · rfl
  · unfold together
    decide +kernel
  · intro b
    unfold together
    rw [Fintype.existsUnique_iff_card_one]
    revert b
    decide +kernel
  · intro b c d h
    unfold together
    rw [Fintype.existsUnique_iff_card_one]
    revert b c d
    decide +kernel

theorem system_proof : H 7 := by
  simpa [H] using resolution seven_proof

theorem code_proof : ∃ D : Families.Blocks 43 22, ∃ r, Resolution D r ∧
    Families.Attains 3 (Families.cubic D) ∧ Families.Optimal 43 3 22 := by
  obtain ⟨k,D,r,h⟩ := (show Present 43 from system_proof)
  have eq : k = 22 := by have := h.count; omega
  subst k
  have hw := (Families.cubic_code (by decide : 1 ≤ 43) h.sts h.count).1
  exact ⟨D,r,h,hw,Families.optimal_of_attains (by decide) (by decide) hw⟩

theorem reduction_proof : ExistenceInput ↔ ∀ i ∈ remaining, H i := by
  rw [HananiSeeds.reduction]
  constructor
  · exact fun h i hi => h i (mem_of_mem_erase hi)
  · intro h i hi
    by_cases e : i = 7
    · subst i
      exact system_proof
    exact h i (mem_erase.mpr ⟨e,hi⟩)

end ParticleLoss.FortyThree
