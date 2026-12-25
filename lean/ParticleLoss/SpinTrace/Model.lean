/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Rotation.Model
public import ParticleLoss.Input.Model
public import ParticleLoss.Printed.Model

/-! # One-particle trace and coherent states -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinTrace
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Input
open ParticleLoss.Entropy ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Rotation
open scoped ComplexConjugate
variable {n : ℕ} {U : Power.Modes 2}

def loss (n : ℕ) (e : Occ 2 1) : Matrix (Occ 2 n) (Occ 2 (n+1)) ℂ :=
  keep (Boson.splitLoss 2 (n+1) 1) e

def down (n : ℕ) : Op (n+1) →ₗ[ℂ] Op n where
  toFun := send (loss n)
  map_add' _ _ := by simp only [send,Matrix.mul_add,Matrix.add_mul,sum_add_distrib]
  map_smul' _ _ := by
    simp only [send,Matrix.mul_smul,Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]

def up (n : ℕ) (X : Op n) : Op (n+1) :=
  ∑ e, (loss n e)ᴴ * X * loss n e

/-- Kernel in raw symmetric coordinates, expressed in the occupation basis. -/
def operator (n : ℕ) (A : ℕ → TwoMode.Word) : Op n :=
  Matrix.of fun Y Z => root n (index Y) * root n (index Z) * A (index Y) (index Z)

def ket (n : ℕ) (z w : ℂ) := physical n (Printed.coherent n z w)

def test (X : Op n) (z w : ℂ) := star (ket n z w) ⬝ᵥ (X *ᵥ ket n z w)

end ParticleLoss.SpinTrace
