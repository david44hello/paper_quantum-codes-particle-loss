/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.ThreeRates.Model
public import ParticleLoss.TriplingSeries.Model

/-! # Square-free optima and uniform bounds from ordinary quadruple resolutions -/

@[expose] public section
noncomputable section

namespace ParticleLoss.FourRates
open Finset Nested Progression Rates FourDesigns ThreeRates
variable {q u K : ℕ}

def Estimate (q : ℕ) : Prop :=
  ∀ kind : Kind, ∃ J, optimum q 4 1 kind J ∧ 0 < J ∧ 0 < leading q 4 1 ∧
    |(J : ℝ) / leading q 4 1 - 1| ≤ 17 / (q : ℝ)

end ParticleLoss.FourRates
