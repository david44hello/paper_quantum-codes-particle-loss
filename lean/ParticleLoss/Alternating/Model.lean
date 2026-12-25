/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FourFactors.Model
public import ParticleLoss.AlignedSeeds.Model
public import ParticleLoss.TriplingSeries.Model

/-! # Two alternating tripling constructions -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Alternating
open ParticleLoss.Alignment ParticleLoss.FourDesigns ParticleLoss.Families
open ParticleLoss.TriplingSeries
variable {v : ℕ}

/-- Start at fourteen points, and multiply twice the order minus seven by nine. -/
def evenStage (g : ℕ) := (21*9^g+7)/2

/-- Apply the four-point construction once more. -/
def oddStage (g : ℕ) := (63*9^g+5)/2

end ParticleLoss.Alternating
