/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Spectral.Statements
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Finite density matrices and von Neumann entropy -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Entropy
open Finset Matrix ParticleLoss.Bound ParticleLoss.Spectral
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} {K : ℕ}
variable [Fintype A] [Fintype E]
variable {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}

def Density (M : Matrix A A ℂ) : Prop := M.PosSemidef ∧ trace M = 1

/-- The sum of −x log x over eigenvalues, with the continuous value at zero.
Only Hermitian matrices will be used. -/
def entropy [DecidableEq A] (M : Matrix A A ℂ) : ℝ := by
  classical
  exact if h : M.IsHermitian then ∑ i, Real.negMulLog (h.eigenvalues i) else 0

/-- Product of the uniform reference state and the common environmental state. -/
def reference (K : ℕ) (G : E → E → ℂ) : Matrix (Fin K × E) (Fin K × E) ℂ :=
  (K : ℂ)⁻¹ • copies K (Matrix.of G)

/-- Output of a fixed family of Kraus matrices. -/
def send [Fintype J] (R : J → Matrix E A ℂ) (M : Matrix A A ℂ) :=
  ∑ j, R j * M * (R j)ᴴ

def coherent [DecidableEq A] [DecidableEq E] [Fintype J]
    (R : J → Matrix E A ℂ) (M : Matrix A A ℂ) : ℝ :=
  entropy M - entropy (send R M)

end ParticleLoss.Entropy
