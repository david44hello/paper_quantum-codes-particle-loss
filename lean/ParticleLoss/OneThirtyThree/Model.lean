/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SixGroups.Model
public import Mathlib.Data.Fin.VecNotation

/-! # Four groups of twelve and one of eighteen

Each block contains one point of the fifth group and one point of
each ordinary group except the omitted group k. Two binary digits
and a ternary coordinate distinguish the twelve points in each
ordinary group.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.OneThirtyThree
open Finset GroupDesign Hanani HananiGlue

abbrev Pair3 := Fin 3 × Fin 3
abbrev Special := Bool × Pair3
abbrev Site := (Fin 4 × Fin 4 × Fin 3) ⊕ Special
abbrev Binary := Fin 4 × Bool × Fin 4
abbrev Label := Binary × Pair3

def index : Site → Option (Fin 4)
  | .inl (i,_) => some i
  | .inr _ => none

/-- The diagonal entries correspond to omitted positions. -/
def offset (k i : Fin 4) : Fin 4 :=
  (![![0,0,1,3],![0,0,1,1],![0,2,0,0],![0,0,0,0]] k) i

def binary (b : Binary) (i : Fin 4) : Fin 4 :=
  ⟨(b.2.2.val ^^^ (offset b.1 i).val ^^^ (if b.2.1 then i.val else 0)) % 4,
    Nat.mod_lt _ (by decide)⟩

def rank (i k : Fin 4) : Fin 3 :=
  ⟨(if k < i then k.val else k.val-1) % 3,Nat.mod_lt _ (by decide)⟩

def ternary (k : Fin 4) (p : Pair3) (i : Fin 4) : Fin 3 :=
  ![p.1,p.2,p.1+p.2,p.1-p.2] i + rank i k

def entry (l : Label) (i : Fin 4) : Site :=
  .inl (i,binary l.1 i,ternary l.1.1 l.2 i)

def cells (l : Label) : Finset Site :=
  insert (.inr (l.1.2.1,l.2)) ((univ.erase l.1.1).image (entry l))

end ParticleLoss.OneThirtyThree
