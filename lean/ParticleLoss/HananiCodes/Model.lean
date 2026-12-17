/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FortyThree.Model

/-! # Decoders and optimal dimensions for the near parallel construction -/

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiCodes
open Finset Families Hanani HananiGlue Links
variable {n q t : ℕ}

/-- The same triples give the class sizes, the loss decoder and the sharp dimension. -/
def Realized (q : ℕ) : Prop :=
  ∃ D : Blocks q ((q+1)/2), ∃ r, Resolution D r ∧
    6 * classSize D r 3 + 1 = q ∧
    (∀ k, k ≠ r → 3 * classSize D k 3 + 1 = q) ∧
    Attains 3 (cubic D) ∧ Optimal q 3 ((q+1)/2)

end ParticleLoss.HananiCodes
