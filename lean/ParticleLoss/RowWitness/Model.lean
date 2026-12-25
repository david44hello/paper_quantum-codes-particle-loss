/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SlotCount.Model

/-! # A single row witness for each increasing pair or triple -/
@[expose] public section
noncomputable section

namespace ParticleLoss.RowWitness
open Finset ParticleLoss.Families ParticleLoss.SlotCount ParticleLoss.Relabel
variable {q m : ℕ}

abbrev Colors (q m : ℕ) := Fin m → Fin q → ℕ

/-- One row containing the indicated pair as a two-point cell. -/
def PairAt (u : Colors q m) (x y : Fin q) (i : Fin m) : Prop :=
  u i y = u i x ∧ (Ten.cell u i x).card = 2

/-- Three distinct points of one color must occupy a four-point cell. -/
def TripleAt (u : Colors q m) (x y z : Fin q) (i : Fin m) : Prop :=
  u i y = u i x ∧ u i z = u i x

/-- The pair and triple conditions only ask for existence on increasing tuples. -/
structure Tested (u : Colors q m) : Prop where
  sizes : ∀ i x, (Ten.cell u i x).card = 4 ∨ (Ten.cell u i x).card = 2
  pairs : ∀ x y, x < y → ∃ i, PairAt u x y i
  triples : ∀ x y z, x < y → y < z → ∃ i, TripleAt u x y z i

end ParticleLoss.RowWitness
