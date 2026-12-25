/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SixGroups.Orders

@[expose] public section
noncomputable section

namespace ParticleLoss.SixGroups
open Finset GroupDesign Hanani HananiGlue
variable {R : Type} [Field R] [Fintype R] [DecidableEq R]

theorem incidence (S : Finset R) (a : Fin 5 ↪ R) : Design (index S) (cells S a) := by
  exact incidence_proof S a

theorem sizes (S : Finset R) (a : Fin 5 ↪ R) (p : R × R) :
    (cells S a p).card = 4 ∨ (cells S a p).card = 5 ∨ (cells S a p).card = 6 := by
  exact sizes_proof S a p

theorem counts (S : Finset R) :
    Fintype.card (Sites S) = 4*Fintype.card R + 2*S.card ∧
      ∀ i, (fiber (index S) i).card = (keep S i).card := by
  exact counts_proof S

theorem step (S : Finset R) (hq : 5 ≤ Fintype.card R)
    (h : H (Fintype.card R)) (hs : H S.card) : H (4*Fintype.card R + 2*S.card) := by
  exact step_proof S hq h hs

theorem systems : H 26 ∧ H 46 := by
  exact systems_proof

theorem reduction : ExistenceInput ↔ ∀ i ∈ remaining, H i := by
  exact reduction_proof

end ParticleLoss.SixGroups
