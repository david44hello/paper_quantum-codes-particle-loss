/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HigherModes.Proof

@[expose] public section
noncomputable section

namespace ParticleLoss.HigherModes
open Finset Matrix ParticleLoss.Boson ParticleLoss.Power ParticleLoss.SectorAction
variable {q n : ℕ} {M : Matrix (Occ q n) (Occ q n) ℂ}

/-- A nonzero entry requires the same combined occupation in every mode. -/
theorem weights (h : Intertwines M) (A B : Occ q n) (hne : M A B ≠ 0) (i j : Fin q) :
    A.toMultiset.count i + B.toMultiset.count i =
      A.toMultiset.count j + B.toMultiset.count j := by
  exact weights_proof h A B hne i j

/-- A column for a state supported on just one mode has to vanish. -/
theorem pure_column (hq : 3 ≤ q) (hn : 1 ≤ n) (h : Intertwines M)
    (A B : Occ q n) (i : Fin q) (hi : B.toMultiset.count i = n) : M A B = 0 := by
  exact pure_column_proof hq hn h A B i hi

/-- The unitary dual identification used for two modes cannot extend to q ≥ 3. -/
theorem no_unitary (hq : 3 ≤ q) (hn : 1 ≤ n) :
    ¬ ∃ M : Matrix (Occ q n) (Occ q n) ℂ, Mᴴ * M = 1 ∧ Intertwines M := by
  exact no_unitary_proof hq hn

end ParticleLoss.HigherModes
