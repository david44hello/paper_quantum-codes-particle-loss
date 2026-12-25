/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FortyThree.Witness

@[expose] public section
noncomputable section

namespace ParticleLoss.FortyThree
open Finset Hanani HananiGlue HananiDevelopment

theorem seven : Valid first7 (HananiSeeds.residual 7) := by
  exact seven_proof

theorem system : H 7 := by
  exact system_proof

theorem code : ∃ D : Families.Blocks 43 22, ∃ r, Resolution D r ∧
    Families.Attains 3 (Families.cubic D) ∧ Families.Optimal 43 3 22 := by
  exact code_proof

theorem reduction : ExistenceInput ↔ ∀ i ∈ remaining, H i := by
  exact reduction_proof

end ParticleLoss.FortyThree
