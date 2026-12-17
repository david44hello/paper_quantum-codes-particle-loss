/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Starters.Model
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Two finite bijections outside the nine-point line -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Starters
open Finset

/-- Each shape has four points and one mark from each opposite pair. -/
theorem shapes (k : Fin 6) :
    (shape k).card = 4 ∧ ∀ a ∈ shape k, -a ∈ shape k ∧ (a ∈ mark k ∨ -a ∈ mark k) := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
/-- The 72 translated points partition the complement of the subfield. -/
theorem translated : points.card = 72 ∧ outside.card = 72 ∧
    Set.BijOn point (↑points) (↑outside) := by
  have hp : points.card = 72 := by decide +kernel
  have ho : outside.card = 72 := by decide +kernel
  refine ⟨hp,ho,(Finset.image_eq_iff_bijOn_of_card (hp.trans ho.symm).le).mp ?_⟩
  decide +kernel

set_option maxHeartbeats 6000000 in
/-- Normalizing the first coordinate by its sign leaves exactly one
ordered preimage of each ratio outside the subfield. -/
theorem normalized : samples.card = 72 ∧ Set.BijOn ratio (↑samples) (↑outside) := by
  have hs : samples.card = 72 := by decide +kernel
  refine ⟨hs,(Finset.image_eq_iff_bijOn_of_card (hs.trans translated.2.1.symm).le).mp ?_⟩
  decide +kernel

end ParticleLoss.Starters
