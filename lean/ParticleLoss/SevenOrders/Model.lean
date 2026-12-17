/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FiniteStart.Model

/-! # A smaller finite sufficient condition for the two design inputs -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SevenOrders
open ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.FiniteStart
variable {v w s : ℕ}

/-- Three separate resolutions at v suffice. They can have different outer tables. -/
def Three (v : ℕ) := Extension 10 v ∧ Extension 14 v ∧ Extension 16 v

/-- The seventeen independent extension assertions at seven orders. -/
def Seventeen :=
  (Extension 10 34 ∧ Extension 16 34) ∧
  Three 38 ∧ Three 46 ∧ Three 50 ∧
  (Extension 14 58 ∧ Extension 16 58) ∧
  Three 62 ∧ Extension 34 70

/-- The smallest admissible representatives modulo eighteen. -/
def Small (s : ℕ) := s = 2 ∨ s = 4 ∨ s = 8 ∨ s = 10 ∨ s = 14 ∨ s = 16

end ParticleLoss.SevenOrders
