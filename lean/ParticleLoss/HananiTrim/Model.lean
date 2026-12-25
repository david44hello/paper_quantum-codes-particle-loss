/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiOrders.Model

/-! # Removing four or five points of a transversal block -/

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiTrim
open Finset Hanani HananiGlue GroupDesign
variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R]

abbrev Base (R : Type) [CommRing R] := {p : R × R // p ≠ (0,0)}

/-- The extra coordinate may retain its zero. All four slope coordinates lose it. -/
def allowed (R : Type) [CommRing R] [Fintype R] [DecidableEq R]
    (keep : Bool) (i : Transversal.Group) : Finset R :=
  if i = none ∧ keep = true then univ else univ.erase 0

abbrev Site (R : Type) [CommRing R] [Fintype R] [DecidableEq R] (keep : Bool) :=
  {x : Transversal.Group × R // x.2 ∈ allowed R keep x.1}

def group (keep : Bool) (x : Site R keep) : Transversal.Group := x.val.1

def block (keep : Bool) (a : Fin 4 → R) (p : Base R) : Finset (Site R keep) :=
  univ.filter fun x => Transversal.entry a p.val x.val.1 = x.val.2

def remaining : Finset ℕ := (HananiOrders.small.erase 21).erase 30

end ParticleLoss.HananiTrim
