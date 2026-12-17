/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.MixedLift.Model

/-! # One more than a power of nine and every doubling -/
@[expose] public section
noncomputable section

namespace ParticleLoss.NineSeries
open Finset ParticleLoss.Starters ParticleLoss.Relabel ParticleLoss.Families
open ParticleLoss.NineGeometry ParticleLoss.LineGlue ParticleLoss.SortedDesign
open scoped ParticleLoss.Starters
variable {q : ℕ}

abbrev Space (g : ℕ) := Fin g → Nine

/-- Mode counts after r doublings of the augmented affine system. -/
def modes (g r : ℕ) := (9^g+1)*2^r

end ParticleLoss.NineSeries
