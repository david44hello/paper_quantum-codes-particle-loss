/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Input.Model

/-! # Sector actions and the split channel -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Covariance
open Finset Matrix ParticleLoss.Bound ParticleLoss.Entropy ParticleLoss.Input
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} [Fintype A] [Fintype E] [Fintype I]
variable [DecidableEq A] [DecidableEq E] [DecidableEq I]
variable {V : Split I A E} {U : Matrix I I ℂ} {P : Matrix A A ℂ} {Q : Matrix E E ℂ}

def act (U M : Matrix I I ℂ) := U * M * Uᴴ

/-- A mode action on the input and both factors intertwines the split.
The right tensor factor uses transpose on the matrix of amplitudes. -/
structure Respects (V : Split I A E) (U : Matrix I I ℂ)
    (P : Matrix A A ℂ) (Q : Matrix E E ℂ) : Prop where
  input : Uᴴ * U = 1
  left : Pᴴ * P = 1
  right : Qᴴ * Q = 1
  split : ∀ x, Matrix.of (V (U *ᵥ x)) = P * Matrix.of (V x) * Qᵀ

def uniform (I : Type) [Fintype I] [DecidableEq I] : Matrix I I ℂ :=
  (Fintype.card I : ℂ)⁻¹ • 1

end ParticleLoss.Covariance
