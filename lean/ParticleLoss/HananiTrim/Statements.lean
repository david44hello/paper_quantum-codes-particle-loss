/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiTrim.Orders

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiTrim
open Finset Hanani HananiGlue GroupDesign
variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R]

theorem incidence (keep : Bool) {a : Fin 4 → R} (ha : Transversal.slopes a) :
    Design (group keep) (block keep a) := by
  exact incidence_proof keep ha

theorem sizes (keep : Bool) {a : Fin 4 → R} (ha : Transversal.slopes a) (p : Base R) :
    (block keep a p).card = 4 ∨ (block keep a p).card = 5 := by
  exact sizes_proof keep ha p

theorem counts (keep : Bool) :
    Fintype.card (Site R keep) = 4*(Fintype.card R-1) + (allowed R keep none).card ∧
      ∀ i, (fiber (group (R := R) keep) i).card = (allowed R keep i).card := by
  exact counts_proof keep

theorem twenty_one (h4 : H 4) (h5 : H 5) : H 21 := by
  exact twenty_one_proof h4 h5

theorem thirty (h6 : H 6) : H 30 := by
  exact thirty_proof h6

theorem reduction : ExistenceInput ↔ ∀ i ∈ remaining, H i := by
  exact reduction_proof

end ParticleLoss.HananiTrim
