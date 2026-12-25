/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.RowDistances.Model

/-! # Coloring the even steps and their translated copies -/
@[expose] public section
noncomputable section

namespace ParticleLoss.CycleColors
open Finset ParticleLoss.Tripling ParticleLoss.ShiftParity ParticleLoss.RowPattern
open ParticleLoss.RowPositions
open ParticleLoss.RowDistances
open scoped ParticleLoss.ShiftParity
variable {n : ℕ}

def Matching (m : Position n → Position n) : Prop :=
  Function.Involutive m ∧ ∀ x, m x ≠ x

/-- A sign is specified from the even side of every vertical edge. -/
def partner (u x : Position n) := if parity x = 0 then x+u else x-u

def bottom (u x : Position n) := if parity x = 0 then x else x-u

def color (d : ℕ) (x : Position n) : Fin 3 :=
  if x.val+d < width n then ⟨(x.val / d) % 2,by omega⟩ else 2

def shade (d : ℕ) (u x : Position n) := color d (bottom u x)

/-- Each vertex takes the forward edge, backward edge, or its vertical edge
according to the prescribed color. -/
def move (d : ℕ) (u : Position n) (c : Fin 3) (x : Position n) :=
  if shade d u x = c then x+pos d
  else if shade d u (x-pos d) = c then x-pos d else partner u x

end ParticleLoss.CycleColors
