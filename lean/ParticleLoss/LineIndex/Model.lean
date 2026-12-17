/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.PlaneRows.Model

/-! # The twelve mixed rows at one nine-point line -/
@[expose] public section
noncomputable section

namespace ParticleLoss.LineIndex
open Finset ParticleLoss.Starters ParticleLoss.PlaneRows
open scoped ParticleLoss.Starters
variable {t s x y : Plane} {L l : Finset Plane}

def IsLine (L : Finset Plane) : Prop :=
  ∃ t s : Plane, s ≠ 0 ∧ L = line t s

def Belongs (L l : Finset Plane) : Prop :=
  ∃ t s : Plane, s ≠ 0 ∧ L = line t s ∧ l = small t s

abbrev Rows (L : Finset Plane) := {l : Finset Plane // Belongs L l}

/-- All three-point affine lines in the nine-element field. -/
def short (a b : Nine) : Finset Nine :=
  univ.image (fun r : Three => a+b*(algebraMap Three Nine r))

def directions : Finset (Finset Nine) :=
  univ.biUnion fun a : Nine => (univ.erase (0 : Nine)).image (short a)

end ParticleLoss.LineIndex
