/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FortySix.Data

/-! # Checking the twenty-three base partitions -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FortySix
open Finset ParticleLoss.OrbitCert ParticleLoss.Families ParticleLoss.SortedDesign
open ParticleLoss.TriplingSeries
variable {p : ℕ}

set_option maxHeartbeats 10000000 in
theorem sizes : GoodSizes (color digits) := by
  unfold GoodSizes
  decide +kernel

end ParticleLoss.FortySix
