/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.RowPositions.Model

/-! # Distances left to the partial rows -/
@[expose] public section
noncomputable section

namespace ParticleLoss.RowDistances
open Finset ParticleLoss.Tripling ParticleLoss.ShiftParity ParticleLoss.RowPattern
open ParticleLoss.RowPositions
open scoped ParticleLoss.ShiftParity
variable {n : ℕ}

abbrev Batch (n : ℕ) := Fin (n+1)

def diameter (n : ℕ) := 6*n+4
def evenStep (k : Batch n) := 4*n+2+2*k.val
def oddStep (i : Fin 3) (k : Batch n) :=
  if i = 0 then (if k.val = n then 4*n+3 else 2*k.val+1)
  else 4*n+3+2*k.val

def Remaining (n : ℕ) (i : Fin 3) (d : ℕ) : Prop :=
  d = diameter n ∨ (∃ k : Batch n, d = evenStep k) ∨ (∃ k : Batch n, d = oddStep i k)

def Matched (R : Residual n) (i : Fin 3) (x y : Position n) : Prop :=
  ∃ f k, x ∈ R i f k ∧ y ∈ R i f k

end ParticleLoss.RowDistances
