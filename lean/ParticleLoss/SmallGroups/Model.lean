/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.GroupDesign.Model
public import Mathlib.Algebra.Ring.Fin

/-! # Small ingredients for the group-divisible construction -/

@[expose] public section
noncomputable section

namespace ParticleLoss.SmallGroups
open Finset Kirkman GroupDesign
variable {X G I : Type}

def fourBlock (p : Fin 3 × Fin 3) : Finset (Fin 4 × Fin 3) :=
  {(0,p.1), (1,p.2), (2,p.1+p.2), (3,p.1+2*p.2)}

def offset (i : Fin 5) : Fin 3 := if i = 2 ∨ i = 3 then 1 else 0

def fiveBlock (p : Fin 5 × Fin 3) : Finset (Fin 5 × Fin 3) :=
  (univ.erase p.1).image (fun i => (i,p.2+offset (i-p.1)))

/-- Seven translates of a partition on three copies of the residues
modulo seven, followed by the three remaining transversal classes. -/
def twentyOne (i : Fin 10) (x : Fin 21) : ℕ :=
  let j := x.val / 7
  let z := x.val % 7
  if i.val < 7 then
    let y := (z+7-i.val) % 7
    if y = 1 ∨ y = 2 ∨ y = 4 then 7+j
    else (y * (if j = 0 then 1 else if j = 1 then 4 else 2)) % 7
  else
    let t := if i.val = 7 then 1 else if i.val = 8 then 2 else 4
    (z+14-t*(if j = 0 then 0 else if j = 1 then 1 else 3)) % 7

end ParticleLoss.SmallGroups
