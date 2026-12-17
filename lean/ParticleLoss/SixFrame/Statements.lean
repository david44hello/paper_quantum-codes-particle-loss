/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SixFrame.Proof

@[expose] public section
noncomputable section

namespace ParticleLoss.SixFrame
open Finset Starter HananiFrame
variable {X G : Type} [Fintype X]

theorem certify {g : X → G} {u : Colors X} (h : Test g u) :
    Frame g (rows u) := by
  exact certify_proof h

theorem check : Test Prod.fst colors := by
  exact check_proof

theorem frame : Frame Prod.fst (rows colors) := by
  exact frame_proof

end ParticleLoss.SixFrame
