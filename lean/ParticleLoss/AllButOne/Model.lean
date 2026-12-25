/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.OneThirtyThree.Model

/-! # Avoiding the index eight in both inputs of the recursion -/

@[expose] public section
noncomputable section

namespace ParticleLoss.AllButOne
open Finset GroupDesign Hanani HananiGlue KirkmanOrders Families
open SixGroups (Label entry)
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] {n q : ℕ}

def keep (S T : Finset R) (i : Label) : Finset R :=
  if i = none then S else if i = some 4 then T else univ

abbrev Sites (S T : Finset R) := {p : Label × R // p.2 ∈ keep S T p.1}

def index (S T : Finset R) (x : Sites S T) : Label := x.val.1

def cells (S T : Finset R) (a : Fin 5 ↪ R) (p : R × R) : Finset (Sites S T) :=
  univ.filter fun x => entry a p (index S T x) = x.val.2

end ParticleLoss.AllButOne
