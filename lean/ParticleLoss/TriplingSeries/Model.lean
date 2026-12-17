/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.ResidualFactors.Model
public import ParticleLoss.NineSeries.Model
public import ParticleLoss.TwentyTwo.Model

/-! # Orders covered by the three-group construction -/
@[expose] public section
noncomputable section

namespace ParticleLoss.TriplingSeries
open ParticleLoss.Families ParticleLoss.FourDesigns ParticleLoss.SortedDesign
variable {v : ℕ}

/-- The augmented orders left after using the three-group step. -/
def RemainingOrders : Prop :=
  ∀ v : ℕ, 2 < v → v % 12 = 10 ∨ v % 36 = 2 ∨ v % 36 = 14 → Aug v

/-- An augmented family with attained dimensions and recovery maps. -/
def Family (v : ℕ) : Prop :=
  Series v ∧ ∀ r : ℕ, ∃ k, ∃ D : Blocks (v*2^r) k, Augmented D ∧
    Attains 4 (quartic D) ∧ 6*(k+1) = (v*2^r+1)*(v*2^r+2)

end ParticleLoss.TriplingSeries
