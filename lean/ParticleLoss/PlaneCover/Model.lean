/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.PlaneRows.Model

/-! # Off-line triples and normalized affine coordinates -/
@[expose] public section
noncomputable section

namespace ParticleLoss.PlaneCover
open Finset ParticleLoss.Starters
open ParticleLoss.PlaneRows
open scoped ParticleLoss.Starters
variable {t s x y z : Plane} {k : Fin 6}

def Off (x y z : Plane) : Prop := x ≠ y ∧ z ∉ line x (y-x)

def Contains (x y z : Plane) (a : Finset Plane × Finset Plane) : Prop :=
  Mixed a.1 a.2 ∧ x ∈ a.2 ∧ y ∈ a.2 ∧ z ∈ a.2

end ParticleLoss.PlaneCover
