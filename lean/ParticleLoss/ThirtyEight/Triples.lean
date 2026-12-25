/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.ThirtyEight.Data

/-! # Checking triples through the two origins -/
@[expose] public section
noncomputable section

namespace ParticleLoss.ThirtyEight
open Finset ParticleLoss.OrbitCert ParticleLoss.Families ParticleLoss.SortedDesign
variable {p : ℕ}

set_option maxHeartbeats 5000000 in
theorem triples : ∀ (i : Fin 2) (y z : Point 19),
    (i,0) ≠ y → (i,0) ≠ z → y ≠ z →
    TripleHit (color digits) i y z (tripleAt i y z) := by
  unfold TripleHit
  decide +kernel

end ParticleLoss.ThirtyEight
