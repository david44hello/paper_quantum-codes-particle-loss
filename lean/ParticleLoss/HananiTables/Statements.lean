/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiTables.Reduction

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiTables
open Finset Hanani HananiGlue HananiDevelopment

theorem check4 : Valid row4 lastRow := by
  exact check4_proof

theorem check6 : Valid row6 lastRow := by
  exact check6_proof

theorem check10 : Valid row10 lastRow := by
  exact check10_proof

theorem check11 : Valid row11 lastRow := by
  exact check11_proof

theorem check13 : Valid row13 lastRow := by
  exact check13_proof

theorem check17 : Valid row17 lastRow := by
  exact check17_proof

theorem check29 : Valid row29 lastRow := by
  exact check29_proof

theorem systems : ∀ i ∈ covered, H i := by
  exact systems_proof

theorem reduction : ExistenceInput ↔ ∀ i ∈ remaining, H i := by
  exact reduction_proof

end ParticleLoss.HananiTables
