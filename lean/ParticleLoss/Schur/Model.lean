/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SectorAction.Model
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Separating phase characters and irreducibility -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Schur
open Finset Matrix ParticleLoss.Raw ParticleLoss.Tensor ParticleLoss.Nested
open ParticleLoss.Power ParticleLoss.SectorAction ParticleLoss.Covariance
open scoped ComplexOrder ComplexConjugate
variable {q n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {D : Modes q → Matrix I I ℂ}

def Separates (D : Modes q → Matrix I I ℂ) : Prop :=
  ∀ i j, i ≠ j → ∃ (X : Modes q) (z : I → ℂ), Xᴴ * X = 1 ∧ D X = diagonal z ∧ z i ≠ z j

/-- Two nonzero matrix entries link any prescribed pair of indices. -/
def Linked (D : Modes q → Matrix I I ℂ) : Prop :=
  ∀ i j, ∃ (k : I) (X Y : Modes q),
    Xᴴ * X = 1 ∧ Yᴴ * Y = 1 ∧ D X k i ≠ 0 ∧ D Y j k ≠ 0

def Simple (D : Modes q → Matrix I I ℂ) : Prop :=
  Nonempty I ∧ ∀ W : Submodule ℂ (I → ℂ),
    (∀ X : Modes q, Xᴴ * X = 1 → ∀ v ∈ W, D X *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

def Commutes (D : Modes q → Matrix I I ℂ) (M : Matrix I I ℂ) : Prop :=
  ∀ X : Modes q, Xᴴ * X = 1 → D X * M = M * D X

def turn (i : Fin q) (z : ℂ) : Modes q := diagonal fun j => if j = i then z else 1

end ParticleLoss.Schur
