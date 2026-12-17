/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SmallGroups.Model
import Mathlib.Tactic

/-! # Checking the three explicit tables -/

@[expose] public section
noncomputable section

namespace ParticleLoss.SmallGroups
open Finset Kirkman GroupDesign
variable {X G I : Type}

set_option maxHeartbeats 2000000 in
theorem four_proof : Design Prod.fst fourBlock ∧ ∀ i, (fourBlock i).card = 4 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · decide +kernel
  · intro x y h
    rw [Fintype.existsUnique_iff_card_one]
    revert x y
    decide +kernel
  · decide +kernel

set_option maxHeartbeats 2000000 in
theorem five_proof : Design Prod.fst fiveBlock ∧ ∀ i, (fiveBlock i).card = 4 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · decide +kernel
  · intro x y h
    rw [Fintype.existsUnique_iff_card_one]
    revert x y
    decide +kernel
  · decide +kernel

set_option maxHeartbeats 2000000 in
theorem twenty_one_proof : Table twentyOne := by
  constructor
  · decide +kernel
  · intro x y h
    rw [Fintype.existsUnique_iff_card_one]
    revert x y
    decide +kernel

end ParticleLoss.SmallGroups
