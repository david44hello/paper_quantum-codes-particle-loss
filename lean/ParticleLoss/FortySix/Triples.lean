/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FortySix.Data

/-! # Triples through each of the two origins -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FortySix
open Finset ParticleLoss.OrbitCert ParticleLoss.Families ParticleLoss.SortedDesign
open ParticleLoss.TriplingSeries
variable {p : ℕ}

set_option maxHeartbeats 10000000 in
theorem triples : ∀ (i : Fin 2) (y z : Point 23),
    (i,0) ≠ y → (i,0) ≠ z → y ≠ z →
    TripleHit (color digits) i y z (tripleAt i y z) := by
  unfold TripleHit
  decide +kernel

end ParticleLoss.FortySix
