/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Transversal.Model
public import ParticleLoss.FieldStarter.Model
public import Mathlib.FieldTheory.Finite.GaloisField

/-! # The recursive range for Kirkman triple systems -/

@[expose] public section
noncomputable section

namespace ParticleLoss.KirkmanOrders
open Finset Families Kirkman GroupDesign
variable {n q p r : ℕ}

def Window (q : ℕ) : Prop := ∀ t : ℕ, t ≤ q → K q → K t → K (4*q+t)

def Usable (q : ℕ) : Prop :=
  q = 4 ∨ q = 8 ∨ q = 9 ∨ q = 16 ∨ q % 6 = 1 ∨ q % 6 = 5

end ParticleLoss.KirkmanOrders
