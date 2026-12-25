/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.OneOhNine.Model
import Mathlib.Tactic

/-! # Kernel checks for the starting classes at index 18 -/

@[expose] public section
noncomputable section

namespace ParticleLoss.OneOhNine
open Finset Hanani HananiGlue HananiDevelopment

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem check18_proof : Valid row18 HananiTables.lastRow := by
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

end ParticleLoss.OneOhNine
