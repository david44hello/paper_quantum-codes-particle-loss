/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EightyFive.Reduction

@[expose] public section
noncomputable section

namespace ParticleLoss.EightyFive
open Finset Hanani HananiGlue HananiDevelopment

theorem check14 : Valid row14 HananiTables.lastRow := by
  exact check14_proof

theorem systems : ∀ i ∈ covered, H i := by
  exact systems_proof

theorem reduction : ExistenceInput ↔ ∀ i ∈ remaining, H i := by
  exact reduction_proof

end ParticleLoss.EightyFive
