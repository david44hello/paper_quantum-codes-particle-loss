/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.ThirtyEight.Data

/-! # Checking the 25 original partitions -/
@[expose] public section
noncomputable section

namespace ParticleLoss.ThirtyEight
open Finset ParticleLoss.OrbitCert ParticleLoss.Families ParticleLoss.SortedDesign
variable {p : ℕ}

set_option maxHeartbeats 4000000 in
theorem sizes : GoodSizes (color digits) := by
  unfold GoodSizes
  decide +kernel

end ParticleLoss.ThirtyEight
