/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.AlignedSeeds.Model
public import ParticleLoss.Ten.Statements
import Mathlib.Tactic

/-! # The fourteen-point arrangement -/
@[expose] public section
noncomputable section

namespace ParticleLoss.AlignedSeeds
open Finset ParticleLoss.Relabel ParticleLoss.Families ParticleLoss.Alignment
open ParticleLoss.StemGlue ParticleLoss.Tripling
variable {V R : Type} {v : ℕ}

set_option maxHeartbeats 8000000 in
/-- A second resolution at fourteen in which four rows close on four points. -/
theorem aligned_table : Augmented (Ten.classes color) ∧
    ClosedRows (Ten.classes color) {0,1,2,3} {0,1,2,3} := by
  constructor
  · apply Ten.certify
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · have hc : ∀ i ∈ ({0,1,2,3} : Finset (Fin 39)), ∀ x ∈ ({0,1,2,3} : Finset (Fin 14)),
        Ten.cell color i x ⊆ {0,1,2,3} := by decide +kernel
    intro i hi x hx
    exact ⟨_,⟨x,rfl⟩,(Ten.mem color i x x).mpr rfl,hc i hi x hx⟩

/-- Fourteen is an aligned order. -/
theorem fourteen : Seed 14 := by
  exact ⟨_,_,aligned_table.1,_,_,by decide,by decide,aligned_table.2⟩

end ParticleLoss.AlignedSeeds
