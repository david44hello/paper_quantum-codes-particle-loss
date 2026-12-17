/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Spin.Model
public import ParticleLoss.TwoMode.Statements
public import ParticleLoss.Polarization.Quadratic

/-! # The two-mode pairing and complex polarization -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Spin
open Finset ParticleLoss.TwoMode
open scoped ComplexConjugate
variable {N K n : ℕ}

end ParticleLoss.Spin
