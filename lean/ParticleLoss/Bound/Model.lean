/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Channel
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section
noncomputable section

namespace ParticleLoss.Bound
open Finset Matrix
open scoped ComplexConjugate

variable {I A E J : Type} {K : ℕ}
variable [Fintype I] [Fintype A] [Fintype E] [Fintype J] [DecidableEq A] [DecidableEq E]

/-- Norm preservation in the occupation basis. -/
def Normalized (V : Split I A E) : Prop :=
  ∀ x, (∑ a, ∑ e, V x a e * conj (V x a e)) = ∑ i, x i * conj (x i)

/-- Survivor marginal for a split pure state, before any further trace. -/
def output (X : A → E → ℂ) : Matrix A A ℂ :=
  Matrix.of X * (Matrix.of X)ᴴ

/-- A further trace is a trace-preserving operation taking the survivor
marginal to the lost one. Its image on the identity is a scalar identity.
The scalar is unconstrained here and is determined by the traces. -/
structure Further (V : Split I A E) (R : J → Matrix E A ℂ) (d : ℝ) : Prop where
  tp : ∑ i, (R i)ᴴ * R i = 1
  uniform : ∑ i, R i * (R i)ᴴ = (d : ℂ) • (1 : Matrix E E ℂ)
  simulate : ∀ x, ∑ i, R i * output (V x) * (R i)ᴴ = Matrix.of (marginal (V x) (V x))

/-- The survivor output for the unnormalized code projector. -/
def survivorSum (V : Split I A E) (W : Fin K → I → ℂ) : Matrix A A ℂ :=
  ∑ k, output (V (W k))

def defect (R : J → Matrix E A ℂ) (B : Matrix A A ℂ) (G : E → E → ℂ)
    (i : J) : Matrix E A ℂ := R i * B - Matrix.of G * R i

end ParticleLoss.Bound
