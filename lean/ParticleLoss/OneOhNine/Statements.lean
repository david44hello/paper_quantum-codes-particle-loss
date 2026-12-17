/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.OneOhNine.Reduction

@[expose] public section
noncomputable section

namespace ParticleLoss.OneOhNine
open Finset Hanani HananiGlue HananiDevelopment

theorem check18 : Valid row18 HananiTables.lastRow := by
  exact check18_proof

theorem systems : ∀ i ∈ covered, H i := by
  exact systems_proof

theorem reduction : ExistenceInput ↔ ∀ i ∈ remaining, H i := by
  exact reduction_proof

end ParticleLoss.OneOhNine
