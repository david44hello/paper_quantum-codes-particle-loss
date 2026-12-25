/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Distribution.Model

/-! # One-body detection in code coordinates -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Detection
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers ParticleLoss.OneFrame ParticleLoss.Distribution
open scoped ComplexConjugate
variable {q N n K j : ℕ}
variable {W : Fin K → Occ q n → ℂ}

/-- Ordered compression of an operator. -/
def block (W : Fin K → Occ q n → ℂ) (X : Endo q n) : Matrix (Fin K) (Fin K) ℂ :=
  (basisMatrix W)ᴴ * X * basisMatrix W

/-- Centered ordered one-body matrix unit in the one-particle basis. -/
def testUnit (i k : Fin q) : Occ q 1 → Occ q 1 → ℂ :=
  fun e f => (if e = Equality.mode i ∧ f = Equality.mode k then 1 else 0) -
    if i = k ∧ e = f then (q:ℂ)⁻¹ else 0

end ParticleLoss.Detection
