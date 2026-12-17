/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Affine.Model
public import ParticleLoss.Families.Consequences
public import ParticleLoss.SquareFree.Statements

/-! # The three particle-loss sectors in the same mode labelling -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Affine
open Finset ParticleLoss.Nested ParticleLoss.Families
open scoped ComplexConjugate
variable {q N K L : ℕ}

end ParticleLoss.Affine
