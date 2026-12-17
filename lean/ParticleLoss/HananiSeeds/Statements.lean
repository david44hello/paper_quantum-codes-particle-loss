/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiSeeds.Cases

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiSeeds
open Finset Hanani HananiGlue HananiDevelopment

theorem five : Valid first5 (residual 5) := by
  exact five_proof

theorem nine : Valid first9 (residual 9) := by
  exact nine_proof

theorem systems : H 5 ∧ H 9 := by
  exact systems_proof

theorem reduction : ExistenceInput ↔ ∀ i ∈ remaining, H i := by
  exact reduction_proof

end ParticleLoss.HananiSeeds
