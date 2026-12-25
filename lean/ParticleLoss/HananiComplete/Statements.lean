/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiComplete.Proof

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiComplete
open Finset Families Hanani HananiGlue
variable {q : ℕ}

theorem resolution : Resolution (Nineteen.system table) 24 := by
  exact resolution_proof

theorem sizes : Links.classSize (Nineteen.system table) 24 3 = 8 ∧
    ∀ k, k ≠ 24 → Links.classSize (Nineteen.system table) k 3 = 16 := by
  exact sizes_proof

theorem code : Attains 3 (cubic (Nineteen.system table)) ∧ Optimal 49 3 25 := by
  exact code_proof

theorem existence : ExistenceInput := by
  exact existence_proof

theorem spectrum (hq : 3 ≤ q) : Present q ↔ q % 6 = 1 ∧ q ≠ 7 ∧ q ≠ 13 := by
  exact spectrum_proof hq

theorem realization (hq : 3 ≤ q) (hr : q % 6 = 1) (h7 : q ≠ 7) (h13 : q ≠ 13) :
    HananiCodes.Realized q := by
  exact realization_proof hq hr h7 h13

theorem three_particles (hq : 3 ≤ q) (hr : q % 6 = 1 ∨ q % 6 = 3)
    (h7 : q ≠ 7) (h13 : q ≠ 13) :
    ∃ D : Blocks q ((q+1)/2), Uniform D 3 2 ∧ Attains 3 (cubic D) ∧
      Optimal q 3 ((q+1)/2) := by
  exact three_particles_proof hq hr h7 h13

end ParticleLoss.HananiComplete
