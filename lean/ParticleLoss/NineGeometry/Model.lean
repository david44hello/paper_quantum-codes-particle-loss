/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.PlaneRows.Model
public import ParticleLoss.LineGlue.Model

/-! # Lines and planes in a vector space over the nine-element field -/
@[expose] public section
noncomputable section

namespace ParticleLoss.NineGeometry
open Finset ParticleLoss.Starters
open scoped ParticleLoss.Starters
variable {V : Type} [AddCommGroup V] [Module Nine V] [DecidableEq V]

def ray (x y : V) (a : Nine) : V := x + a • (y-x)
def through (x y : V) : Finset V := univ.image (ray x y)

def IsLine (L : Finset V) : Prop := ∃ x y, x ≠ y ∧ L = through x y
abbrev Line (V : Type) [AddCommGroup V] [Module Nine V] [DecidableEq V] :=
  {L : Finset V // IsLine L}

def coords (x y z : V) (w : Plane) : V := ray x y w.re + w.im • (z-x)
def IsFlat (U : Finset V) : Prop :=
  ∃ x y z, Function.Injective (coords x y z) ∧ U = univ.image (coords x y z)
abbrev Flat (V : Type) [AddCommGroup V] [Module Nine V] [DecidableEq V] :=
  {U : Finset V // IsFlat U}

def Chart (U : Flat V) (f : Plane ↪ V) : Prop :=
  univ.map f = U.val ∧
    ∀ a b : Plane, (PlaneRows.line a (b-a)).map f = through (f a) (f b)

end ParticleLoss.NineGeometry
