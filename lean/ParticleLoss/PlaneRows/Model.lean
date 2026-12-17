/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Starters.Model

/-! # The mixed rows in the affine plane over the field of order nine -/
@[expose] public section
noncomputable section

namespace ParticleLoss.PlaneRows
open Finset ParticleLoss.Starters
open scoped ParticleLoss.Starters
variable {t s x y z : Plane} {k : Fin 6}

/-- Similarity of the 81-element field viewed as a plane. -/
def act (t s a : Plane) := t + s*a

def small (t s : Plane) : Finset Plane :=
  univ.image fun h : Three => act t s (embed h)

def line (t s : Plane) : Finset Plane :=
  univ.image fun h : Nine => act t s (algebraMap Nine Plane h)

def block (t s : Plane) (k : Fin 6) := (shape k).image (act t s)

/-- Identify equal rows and equal blocks as sets of points. -/
def Mixed (l B : Finset Plane) : Prop :=
  ∃ t s : Plane, s ≠ 0 ∧ ∃ k : Fin 6, l = small t s ∧ B = block t s k

end ParticleLoss.PlaneRows
