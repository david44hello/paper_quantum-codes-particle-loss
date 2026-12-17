/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Rates.Model
public import Mathlib.Algebra.Order.Floor.Div

@[expose] public section
noncomputable section

namespace ParticleLoss.Comparison
open Finset Nested Progression Rates
open scoped ComplexConjugate

variable {q u m N t K : ℕ}

/-- The number given by rounding up the block count divided by the
number of loss sets. This is a numerical comparison, independent of any
general lower-bound theorem for other packings. -/
def rounded (D : Design q N t K) : ℕ := (blocks D).card ⌈/⌉ q.choose t

end ParticleLoss.Comparison
