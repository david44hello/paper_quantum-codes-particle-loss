/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Schur.Model
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # The dual identification in more than two modes

The conjugate action is the dual action in orthonormal coordinates.
Use the same intertwining equation as for the two-mode reversal.
-/
@[expose] public section
noncomputable section

namespace ParticleLoss.HigherModes
open Finset Matrix ParticleLoss.Boson ParticleLoss.Power ParticleLoss.SectorAction
variable {q n : ℕ} {M : Matrix (Occ q n) (Occ q n) ℂ}

/-- Intertwine the conjugate symmetric power with the symmetric power
for every special unitary change of modes. -/
def Intertwines (M : Matrix (Occ q n) (Occ q n) ℂ) : Prop :=
  ∀ U : Modes q, Uᴴ * U = 1 → U.det = 1 →
    sym U n * M = M * (sym U n).map star

end ParticleLoss.HigherModes
