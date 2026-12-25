/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Bound.Model
public import Mathlib.Analysis.Matrix.PosDef

/-! # Loss operators restricted to the code

Each restricted operator is a matrix from logical to survivor coordinates.
The joint matrix of normalized copies has columns indexed by a logical
basis label and a diagonalized loss label.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.Copies
open Finset Matrix
open scoped ComplexConjugate ComplexOrder
variable {I A E : Type} {K : ℕ} [Fintype A] [Fintype E] [DecidableEq E]
variable {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}
variable {U : Matrix E E ℂ} {d : E → ℝ}

def errors (V : Split I A E) (W : Fin K → I → ℂ) (e : E) : Matrix A (Fin K) ℂ :=
  Matrix.of fun a k => V (W k) a e

/-- The convention linear in the first vector makes the column Gram Gᵀ. -/
structure Resolves (G : E → E → ℂ) (U : Matrix E E ℂ) (d : E → ℝ) : Prop where
  unitary : Uᴴ * U = 1 ∧ U * Uᴴ = 1
  positive : ∀ e, 0 < d e
  diagonalizes : Uᴴ * (Matrix.of G)ᵀ * U = diagonal fun e => (d e : ℂ)

def mixed (V : Split I A E) (W : Fin K → I → ℂ) (U : Matrix E E ℂ) (k : Fin K) :=
  Matrix.of (V (W k)) * U

def normalized (V : Split I A E) (W : Fin K → I → ℂ) (U : Matrix E E ℂ)
    (d : E → ℝ) : Matrix A (Fin K × E) ℂ :=
  Matrix.of fun a p => mixed V W U p.1 a p.2 / (Real.sqrt (d p.2) : ℂ)

end ParticleLoss.Copies
