/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiSeeds.Model
import Mathlib.Tactic

/-! # The cyclic class for 31 points -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HananiSeeds
open Finset Hanani HananiGlue HananiDevelopment
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem five_proof : Valid first5 (residual 5) := by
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

end ParticleLoss.HananiSeeds
