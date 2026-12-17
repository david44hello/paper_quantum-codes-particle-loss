/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Rates.Model
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Ratios of sector dimensions before rounding to a code dimension -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Endpoints
open Rates Progression
variable {q u N t : ℕ}

def ratio (u N t : ℕ) (kind : Kind) : ℝ :=
  (dim u (N-t) kind : ℝ) / dim u t kind

end ParticleLoss.Endpoints
