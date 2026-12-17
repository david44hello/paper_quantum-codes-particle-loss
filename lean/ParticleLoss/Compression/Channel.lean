/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Compression.Model
public import ParticleLoss.Holes.Statements
public import ParticleLoss.Equality.Annihilation
public import ParticleLoss.Successive.Trace

/-! # The physical one-loss amplitudes in both sectors -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Compression
open Finset ParticleLoss.Nested ParticleLoss.Boson
open scoped ComplexConjugate
variable {q N K : ℕ} {I A E : Type}

end ParticleLoss.Compression
