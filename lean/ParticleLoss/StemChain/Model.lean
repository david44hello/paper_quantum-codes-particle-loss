/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EvenFactors.Model
public import ParticleLoss.AlignedSeeds.Model
public import ParticleLoss.TriplingSeries.Model

/-! # A sequence of orders with fixed excess over twice the preceding order -/
@[expose] public section
noncomputable section

namespace ParticleLoss.StemChain
open ParticleLoss.Subsystem ParticleLoss.FourDesigns ParticleLoss.TriplingSeries ParticleLoss.Families

/-- The order reached after j steps of doubling the gap from the previous order. -/
def order (s k j : ℕ) := (s+12*k+6)*2^j-(12*k+6)

/-- The four-point system on the first four rows of the aligned table. -/
def corner (i : Fin 4) (x : Fin 4) : ℕ :=
  AlignedSeeds.color (Fin.castLE (by decide) i) (Fin.castLE (by decide) x)

end ParticleLoss.StemChain
