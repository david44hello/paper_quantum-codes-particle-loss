/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SmallGroups.Model
public import Mathlib.Data.Fintype.Sum

/-! # Two systems built from affine tetrahedra over the ternary field -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Tetrahedra
open Finset Kirkman GroupDesign

abbrev V := Fin 3 × Fin 3 × Fin 3
abbrev W := Fin 3 × Fin 3

/-- The fibers are the lines parallel to (1,1,−1). -/
def group (x : V) : W := (x.2.1-x.1, x.2.2+x.1)

def first (x : V) : Finset V :=
  {x,x+(1,0,0),x+(0,1,0),x+(0,0,1)}

def second (x : V) : Finset V :=
  {x,x+(1,1,0),x+(2,0,2),x+(1,2,1)}

def block : Bool × V → Finset V
  | (false,x) => first x
  | (true,x) => second x

/-- The six unoriented edge directions of the second tetrahedron. -/
def direction : Fin 6 → V :=
  ![(1,1,0), (1,0,1), (1,2,1), (2,1,1), (0,1,1), (1,1,1)]

abbrev Extended := V ⊕ Fin 6
abbrev Index := V ⊕ (Fin 6 × W)

def extendedGroup : Extended → Option W
  | .inl x => some (group x)
  | .inr _ => none

/-- Attach one extra point to each parallel class of nine lines.
Choose the representative with first coordinate zero, or with second
coordinate zero for the direction (0,1,1). -/
def extendedBlock : Index → Finset Extended
  | .inl x => (first x).map Function.Embedding.inl
  | .inr (i,p) =>
    let d := direction i
    let a : V := if d.1 = 0 then (p.1,0,p.2) else (0,p.1,p.2)
    {.inr i,.inl a,.inl (a+d),.inl (a-d)}

end ParticleLoss.Tetrahedra
