/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.OneFrame.Model

/-! # The code projector and the degree-one distributions -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Distribution
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers ParticleLoss.OneFrame
open scoped ComplexConjugate
variable {q N n K j : ℕ}
variable {W : Fin K → Occ q n → ℂ}

def basisMatrix (W : Fin K → Occ q n → ℂ) : Matrix (Occ q n) (Fin K) ℂ :=
  Matrix.of fun B k => W k B

def proj (W : Fin K → Occ q n → ℂ) : Endo q n :=
  basisMatrix W * (basisMatrix W)ᴴ

/-- Normalization by sector dimension divided by code dimension. -/
def A (W : Fin K → Occ q n → ℂ) (j : ℕ) : ℝ :=
  ((dimSym q n:ℝ)/K) * (hs (proj W) (part q n j (proj W))).re

def B₁ (W : Fin K → Occ q n → ℂ) : ℝ :=
  ((dimSym q n:ℝ)/K) * (hs (proj W) (OneFrame.phi (proj W))).re

end ParticleLoss.Distribution
