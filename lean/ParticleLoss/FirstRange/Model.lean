/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FortySix.Model
public import ParticleLoss.Alternating.Model
public import ParticleLoss.EightInTwentyTwo.Model
public import ParticleLoss.ThirtyEight.Model

/-! # Explicit families and the orders left after the pair construction -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FirstRange
open ParticleLoss.FourDesigns ParticleLoss.Families ParticleLoss.TriplingSeries
variable {v : ℕ}

/-- The affine and alternating families and the two fixed larger stems. -/
def Explicit (v : ℕ) : Prop :=
  ∃ j : ℕ, v = 9^j+1 ∨ v = Alternating.evenStage j ∨ v = Alternating.oddStage j ∨
    v = StemChain.order 4 0 j ∨ v = 14*2^j-6

/-- At stage two and beyond, the needed input 12k+10 is strictly smaller. -/
def FromPair (v : ℕ) : Prop :=
  ∃ k j : ℕ, 2 ≤ j ∧ v = StemChain.order 2 k j

/-- The only orders still requested by this reduction. -/
def Remaining : Prop :=
  ∀ v : ℕ, 70 ≤ v → v % 12 = 2 ∨ v % 12 = 10 →
    ¬ Explicit v → ¬ FromPair v → Aug v

end ParticleLoss.FirstRange
