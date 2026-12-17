/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Holes.Model
public import ParticleLoss.SquareFree.Statements
public import ParticleLoss.RecoveryCriterion.Statements

/-! # Trace preservation and recovery for one lost particle -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Holes
open Finset ParticleLoss.Nested
open scoped ComplexConjugate
variable {q N K : ℕ}

end ParticleLoss.Holes
