/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FortySix.Data

/-! # Every pair including the seven additional matchings -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FortySix
open Finset ParticleLoss.OrbitCert ParticleLoss.Families ParticleLoss.SortedDesign
open ParticleLoss.TriplingSeries
variable {p : ℕ}

set_option maxHeartbeats 10000000 in
theorem pairs : ∀ x y : Point 23, x ≠ y →
    PairHit (color digits) x y (pairAt x y) := by
  unfold PairHit
  decide +kernel

end ParticleLoss.FortySix
