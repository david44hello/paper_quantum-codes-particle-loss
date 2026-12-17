/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.TenInTwentyTwo.Model

/-! # Fourteen sufficient embeddings and three exceptional induction indices -/
@[expose] public section
noncomputable section

namespace ParticleLoss.AlternateParents
open ParticleLoss.Subsystem ParticleLoss.FourDesigns ParticleLoss.Families
open ParticleLoss.FiniteStart ParticleLoss.SevenOrders

/-- Separate extension hypotheses. The sixteen-point witness at fifty-eight is omitted. -/
def Inputs :=
  (Extension 10 34 ∧ Extension 16 34) ∧
  Three 38 ∧ Three 46 ∧
  (Extension 14 50 ∧ Extension 16 50) ∧
  Extension 14 58 ∧
  (Extension 14 62 ∧ Extension 16 62) ∧
  Extension 34 70

/-- These orders need only an augmented resolution. -/
def ExceptionAt (v : ℕ) := v = 58 ∨ v = 146 ∨ v = 418

/-- Successors at which a different predecessor supplies all three embeddings. -/
def Alternative (v : ℕ) :=
  v = 158 ∨ v = 170 ∨ v = 406 ∨ v = 430 ∨ v = 1226 ∨ v = 1238 ∨ v = 1250

end ParticleLoss.AlternateParents
