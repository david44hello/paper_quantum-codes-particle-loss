/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Starter.Model
public import Mathlib.FieldTheory.Finite.Basic

/-! # A field partition on two copies and a point at infinity -/

@[expose] public section
noncomputable section

namespace ParticleLoss.FieldStarter
open Finset Families Kirkman Starter
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {h : F}

/-- Choose a sign by comparing opposite cubes. All rotations by a
cube root of unity preserve the choice. -/
def positive (u : F) : Prop :=
  Fintype.equivFin F (u^3) < Fintype.equivFin F (-(u^3))

instance (u : F) : Decidable (positive u) := by
  unfold positive
  infer_instance

/-- The mixed cell labelled u has first coordinate (1−h)u in
the first copy and coordinates 2u and −2hu in the second. Other
nonzero points in the first copy are grouped by their cube. -/
def label (h : F) : Point F → Point F
  | none => none
  | some (false,x) =>
      if x = 0 then none else
      let u := x / (1-h)
      if positive u then some (true,u) else some (false,u^3)
  | some (true,x) =>
      if x = 0 then none else
      let u := x / 2
      if positive u then some (true,u) else some (true,x / (-2*h))

end ParticleLoss.FieldStarter
