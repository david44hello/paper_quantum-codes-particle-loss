/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiGlue.Model
public import ParticleLoss.KirkmanOrders.Model

/-! # Reduction of the Hanani existence theorem to finitely many orders -/

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiOrders
open Finset Hanani HananiGlue GroupDesign KirkmanOrders
variable {n q t : ℕ}

/-- The remaining small indices. An index n means order 6n+1. -/
def small : Finset ℕ := {4,5,6,7,8,9,10,11,13,14,17,18,21,22,26,29,30,46}

def Interval (q : ℕ) : Prop :=
  ∀ t, t ≤ q → H q → H t → H (4*q+t)

end ParticleLoss.HananiOrders
