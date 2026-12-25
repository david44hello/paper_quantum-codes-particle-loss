/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SmallGroups.Model
public import Mathlib.Data.ZMod.Basic

/-! # A truncated transversal design with five groups -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Transversal
open Finset GroupDesign
variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R]

abbrev Group := Option (Fin 4)

def slopes {R : Type} [CommRing R] (a : Fin 4 → R) : Prop :=
  ∀ i j, i ≠ j → IsUnit (a i - a j)

def entry (a : Fin 4 → R) (p : R × R) : Group → R
  | none => p.2
  | some i => p.1 + a i * p.2

/-- Keep the four slope groups and just the subset S of the last group. -/
abbrev Points (S : Finset R) :=
  {z : Group × R // z.1 = none → z.2 ∈ S}

def index (S : Finset R) (z : Points S) : Group := z.val.1

def blocks (S : Finset R) (a : Fin 4 → R) (p : R × R) : Finset (Points S) :=
  univ.filter fun z => entry a p z.val.1 = z.val.2

end ParticleLoss.Transversal
