/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Bound.Statements
public import Mathlib.Analysis.Matrix.PosDef

/-! # Purification, common marginal and survivor spectra -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Spectral
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate ComplexOrder
variable {A E I : Type} {K : ℕ}
variable [Fintype A] [Fintype E]
variable {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}

/-- Concatenate the split amplitudes, with a column for each reference and loss pair. -/
def columns (V : Split I A E) (W : Fin K → I → ℂ) : Matrix A (Fin K × E) ℂ :=
  Matrix.of fun a p => V (W p.1) a p.2

/-- The direct sum of K identical matrices on the environment. -/
def copies (K : ℕ) (M : Matrix E E ℂ) : Matrix (Fin K × E) (Fin K × E) ℂ :=
  Matrix.of fun p r => if p.1 = r.1 then M p.2 r.2 else 0

/-- Output on the normalized code projector. -/
def rho (V : Split I A E) (W : Fin K → I → ℂ) : Matrix A A ℂ :=
  (K : ℂ)⁻¹ • survivorSum V W

/-- Multiplicity measured by the dimension of the ordinary complex eigenspace. -/
def mult (M : Matrix E E ℂ) (z : ℂ) : ℕ :=
  Module.finrank ℂ (Module.End.eigenspace M.mulVecLin z)

/-- A positive eigenvalue whose scalar matrix dominates M in the positive order. -/
def Highest [DecidableEq E] (M : Matrix E E ℂ) (r : ℝ) : Prop :=
  0 < r ∧ 0 < mult M r ∧ ((r : ℂ) • (1 : Matrix E E ℂ) - M).PosSemidef

end ParticleLoss.Spectral
