/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Hanani.Model
public import Mathlib.Data.Fin.VecNotation

/-! # Two almost parallel classes at order thirteen -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Thirteen
open Finset Families Hanani
variable {K : ℕ} {D : Blocks 13 K} {r : Fin K}

/-- Four triples followed by the omitted point. -/
def Profile (R : Fin 13 → Fin 5) : Prop :=
  ∀ k, (univ.filter fun i => R i = k).card = if k = 4 then 1 else 3

def Together (D : Blocks 13 K) (a : Fin K) (i j : Fin 13) : Prop :=
  ∃ B, D a B ∧ i ∈ B ∧ j ∈ B

/-- Grid coordinates after relabelling. Label 4 is the singleton, and
label 0 on each side contains the opposite singleton. The two cases
depend on whether the two triples labelled 0 meet. -/
def place (t : Bool) : Fin 13 → Fin 5 × Fin 5 :=
  if t then ![(0,0),(0,3),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(4,0),(0,4)]
  else ![(0,2),(0,3),(1,1),(1,2),(1,3),(2,0),(2,1),(2,3),(3,0),(3,1),(3,2),(4,0),(0,4)]

end ParticleLoss.Thirteen
