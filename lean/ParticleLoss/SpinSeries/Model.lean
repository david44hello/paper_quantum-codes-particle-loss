/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinKernel.Model
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fin.Tuple.Basic

/-! # A finite family of spins in the operator space -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinSeries
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Power
open ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Rotation ParticleLoss.SpinTrace
open ParticleLoss.SpinKernel
open scoped ComplexConjugate
variable {n : ℕ} {U : Modes 2}

/-- One symmetric power of degree twice the index for each spin 0 through n. -/
abbrev Blocks (n : ℕ) := (j : Fin (n+1)) → H (j.val+j.val)

def step (n : ℕ) : Op (n+1) →ₗ[ℂ] (Op n × H ((n+1)+(n+1))) :=
  (down n).prod (pull (n+1))

/-- The rotation acts on each spin independently. -/
def rotates (n : ℕ) (E : Op n ≃ₗ[ℂ] Blocks n) : Prop :=
  ∀ U : Modes 2, SU U → ∀ A j,
    E (act (sym U n) A) j = sym U (j.val+j.val) *ᵥ E A j

end ParticleLoss.SpinSeries
