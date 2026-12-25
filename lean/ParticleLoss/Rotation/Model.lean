/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Binary.Model
public import ParticleLoss.Schur.Model
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Two-mode rotations and their dual action -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Rotation
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Power
open ParticleLoss.SectorAction ParticleLoss.Covariance
open scoped ComplexConjugate
variable {n m : ℕ} {U : Modes 2}

def SU (U : Modes 2) : Prop := Uᴴ * U = 1 ∧ U.det = 1

def J : Modes 2 := !![0, 1; -1, 0]

def reverse (n : ℕ) : Op n := sym J n

/-- An intertwining equivalence between the two symmetric powers. -/
def Equivalent (n m : ℕ) : Prop :=
  ∃ F : H n ≃ₗ[ℂ] H m, ∀ U : Modes 2, SU U → ∀ v, F (sym U n *ᵥ v) = sym U m *ᵥ F v

def Irreducible (n : ℕ) : Prop :=
  Nonempty (Occ 2 n) ∧ ∀ W : Submodule ℂ (H n),
    (∀ U : Modes 2, SU U → ∀ v ∈ W, sym U n *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

end ParticleLoss.Rotation
