/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Spectral.Statements

/-! # Counting particles in a one-body mode -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Number
open Finset Matrix ParticleLoss.Bound ParticleLoss.Spectral
open scoped ComplexConjugate ComplexOrder
variable {A E I J : Type} {K n : ℕ}
variable [Fintype A] [Fintype E] [Fintype J]
variable {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}
variable {R : J → Matrix E A ℂ} {d : ℝ}

/-- The columns lift v to the survivor sector by adjoining one mode
to each residual occupation. -/
def lifted (R : J → Matrix E A ℂ) (v : E → ℂ) : Matrix A J ℂ :=
  Matrix.of fun a j => ((R j)ᴴ *ᵥ v) a

/-- Counting all n particles amounts to n times the pullback of a
single-particle projector under the further trace. -/
def number (n : ℕ) (R : J → Matrix E A ℂ) (v : E → ℂ) : Matrix A A ℂ :=
  (n : ℂ) • (lifted R v * (lifted R v)ᴴ)

end ParticleLoss.Number
