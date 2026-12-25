/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Degree.Model

/-! # The degree-one frame and its transform -/
@[expose] public section
noncomputable section

namespace ParticleLoss.OneFrame
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers ParticleLoss.Degree
open scoped ComplexConjugate
variable {q N n K j : ℕ}

/-- Remove the scalar trace component from a one-body matrix unit. -/
def unit (n : ℕ) (i k : Fin q) : Endo q n :=
  gen n i k - if i = k then ((n:ℂ)/q) • (1 : Endo q n) else 0

/-- Squared Hilbert–Schmidt multiplier of the traceless generator map. -/
def alpha (q n : ℕ) : ℝ :=
  (dimSym q n:ℝ) * n * ((n:ℝ)+q) / (q * ((q:ℝ)+1))

def frame (X : Endo q n) : Endo q n :=
  ∑ i, ∑ k, hs (unit n i k) X • unit n i k

/-- The distance-one sandwich map, normalized by the frame constant. -/
def phi (X : Endo q n) : Endo q n :=
  (alpha q n : ℂ)⁻¹ • ∑ i, ∑ k, unit n i k * X * (unit n i k)ᴴ

end ParticleLoss.OneFrame
