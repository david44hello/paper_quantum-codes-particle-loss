/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.TwentyTwo.Model
public import ParticleLoss.SortedDesign.Statements
import Mathlib.Tactic

/-! # Direct incidence checks and optimality -/
@[expose] public section
noncomputable section

namespace ParticleLoss.TwentyTwo
open Finset ParticleLoss.Families ParticleLoss.FourDesigns ParticleLoss.SortedDesign

set_option maxHeartbeats 10000000 in
/-- All increasing pairs and triples, with the cell sizes. -/
theorem verified : Good color := by
  unfold Good
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The seed is optimal with the extra word, with all three
sector optima at every positive doubling. -/
theorem codes : Augmented (Ten.classes color) ∧ Attains 4 (quartic (Ten.classes color)) ∧
    Optimal 22 4 92 ∧ Series 22 := by
  exact from_table (by decide) (by decide) color verified

end ParticleLoss.TwentyTwo
