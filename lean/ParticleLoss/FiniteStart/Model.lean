/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Replacement.Model
public import ParticleLoss.Seventy.Model

/-! # A finite sufficient condition for the augmentation input -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FiniteStart
open ParticleLoss.Subsystem ParticleLoss.FourDesigns ParticleLoss.Families
variable {v w a : ℕ}

def Needed (v : ℕ) := v % 12 = 2 ∨ v % 12 = 10

/-- Two separate existence assertions. The two larger tables may differ. -/
def Both (v : ℕ) := Extension 26 v ∧ Extension 34 v

/-- Representatives of the six admissible stem sizes modulo eighteen. -/
def Stem (s : ℕ) := s = 2 ∨ s = 4 ∨ s = 10 ∨ s = 14 ∨ s = 26 ∨ s = 34

def Window (a : ℕ) :=
  ∀ v : ℕ, a ≤ v → v < 3*a-4 → Needed v → Both v

end ParticleLoss.FiniteStart
