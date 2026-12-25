/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Detection.Model

/-! # The separated residual in the degree-one bound -/
@[expose] public section
noncomputable section

namespace ParticleLoss.EqualityClause
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers ParticleLoss.OneFrame ParticleLoss.Distribution ParticleLoss.Detection
open scoped ComplexConjugate
variable {q N n K j : ℕ}
variable {W : Fin K → Occ q n → ℂ}

/-- Separate degree 1 before summing the nonnegative tail. -/
def residual (W : Fin K → Occ q n → ℂ) : ℝ :=
  (W₁ q n 1 - W₁ q n n - (K:ℝ)⁻¹) * A W 1 +
    ∑ j ∈ Icc 2 n, (W₁ q n j - W₁ q n n) * A W j

end ParticleLoss.EqualityClause
