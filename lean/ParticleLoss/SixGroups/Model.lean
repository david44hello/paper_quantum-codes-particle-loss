/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FramePieces.Model
public import ParticleLoss.OneOhNine.Model
public import Mathlib.FieldTheory.Finite.GaloisField

/-! # Truncating two groups of a transversal design -/

@[expose] public section
noncomputable section

namespace ParticleLoss.SixGroups
open Finset GroupDesign Hanani HananiGlue
variable {R : Type} [Field R] [Fintype R] [DecidableEq R]

abbrev Label := Option (Fin 5)

def entry (a : Fin 5 ↪ R) (p : R × R) : Label → R
  | none => p.2
  | some i => p.1 + a i * p.2

def keep (S : Finset R) (i : Label) : Finset R :=
  if i = none ∨ i = some 4 then S else univ

abbrev Sites (S : Finset R) := {p : Label × R // p.2 ∈ keep S p.1}

def index (S : Finset R) (x : Sites S) : Label := x.val.1

def cells (S : Finset R) (a : Fin 5 ↪ R) (p : R × R) : Finset (Sites S) :=
  univ.filter fun x => entry a p (index S x) = x.val.2

def remaining : Finset ℕ := {8,22}

end ParticleLoss.SixGroups
