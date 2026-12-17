/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.KirkmanOrders.Model

/-! # One-loss three-particle codes in the two admissible residue classes -/

@[expose] public section
noncomputable section

namespace ParticleLoss.TripleCodes
open Finset Families Kirkman
variable {q : ℕ}

/-- A partition of a triple system at the specified order suffices in
the one-modulo-six case. No condition is imposed at other orders. -/
def Required (q : ℕ) : Prop :=
  q % 6 = 1 → ∃ m, ∃ D : Blocks q m, Uniform D 3 2 ∧ 2*m = q+1

end ParticleLoss.TripleCodes
