/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Variational.Model

/-! # Isometric dilation and conditioning on the environment -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Dilation
open Finset Matrix MeasureTheory ParticleLoss.Bound ParticleLoss.Entropy
open ParticleLoss.Transport ParticleLoss.Spectral
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} [Fintype A] [Fintype E] [Fintype J]
variable [DecidableEq A] [DecidableEq E] [DecidableEq J]
variable {V : Split I A E} {R : J → Matrix E A ℂ} {d : ℝ}

def stack (R : J → Matrix E A ℂ) : Matrix (E × J) A ℂ :=
  Matrix.of fun p a => R p.2 p.1 a

def joint (R : J → Matrix E A ℂ) (M : Matrix A A ℂ) :=
  stack R * M * (stack R)ᴴ

def partialState (B : Matrix (E × J) (E × J) ℂ) : Matrix E E ℂ :=
  Matrix.of fun e f => ∑ j, B (e,j) (f,j)

def conditional (B : Matrix (E × J) (E × J) ℂ) : ℝ :=
  entropy B - entropy (partialState B)

def slice (E : Type) [DecidableEq E] (j : J) : Matrix E (E × J) ℂ :=
  Matrix.of fun e p => if p = (e,j) then 1 else 0

/-- Copy the first label. Tracing out the second label in the survivor
register gives the same diagonal state as the copy in the environment. -/
def copyLabel (E J : Type) [DecidableEq E] : Split (E × J) (E × J) E :=
  fun x p e => if p.1 = e then x p else 0

end ParticleLoss.Dilation
