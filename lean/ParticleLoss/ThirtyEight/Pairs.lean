/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.ThirtyEight.Data

/-! # Checking all pairs, including those in the extra rows -/
@[expose] public section
noncomputable section

namespace ParticleLoss.ThirtyEight
open Finset ParticleLoss.OrbitCert ParticleLoss.Families ParticleLoss.SortedDesign
variable {p : ℕ}

set_option maxHeartbeats 5000000 in
theorem pairs : ∀ x y : Point 19, x ≠ y →
    PairHit (color digits) x y (pairAt x y) := by
  unfold PairHit
  decide +kernel

end ParticleLoss.ThirtyEight
