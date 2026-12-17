/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FourRates.Model
public import ParticleLoss.FirstRange.Model

/-! # Initial four-particle orders and their seven-mode windows -/

@[expose] public section
noncomputable section

namespace ParticleLoss.FirstBounds
open Finset Families FourDesigns ThreeRates FourRates
variable {q : ℕ}

def Witness (q : ℕ) : Prop :=
  Optimal q 4 ((q+1)*(q+2)/6) ∧
    ∃ m, ∃ D : Blocks q m, Augmented D ∧ Attains 4 (quartic D) ∧
      m+1 = (q+1)*(q+2)/6

end ParticleLoss.FirstBounds
