/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Thirteen.Search
import Mathlib.Tactic

/-! # The table with a vacant corner -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Thirteen
open Finset Families Hanani
variable {K : ℕ} {D : Blocks 13 K} {r : Fin K}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem first_check : check 18 (edges false) (tiles false) [] = true := by
  decide +kernel

end ParticleLoss.Thirteen
