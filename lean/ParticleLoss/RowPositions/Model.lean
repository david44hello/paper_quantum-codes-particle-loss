/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.RowPattern.Model

/-! # Coordinates for three groups of size twelve times n plus eight -/
@[expose] public section
noncomputable section

namespace ParticleLoss.RowPositions
open Finset ParticleLoss.Tripling ParticleLoss.ShiftParity ParticleLoss.RowPattern
open scoped ParticleLoss.ShiftParity
variable {n : ℕ}

abbrev Residual (n : ℕ) := Fin 3 → Factor n → Place n → Edge n

def pos (v : ℕ) : Position n :=
  ⟨v % width n,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))⟩

def doubleEdge (k : Double n) : Edge n :=
  {pos k.val, pos (if k.val = 2*n then 4*n+1 else 4*n-k.val)}

def index (u : Fin 2) (k : Fin n) := if u = 0 then k.val else n+1+k.val

def low (n : ℕ) (i : Fin 3) :=
  if i = 0 then 4*n+2 else if i = 1 then 6*n+4 else 4*n+3

def high (n : ℕ) (i : Fin 3) := if i = 2 then 8*n+4 else 10*n+5

def oddEdge (i : Fin 3) (u : Fin 2) (k : Fin n) : Edge n :=
  {pos (low n i + index u k),pos (high n i - index u k)}

def special (a : Fin 2) (i : Fin 3) : Position n :=
  pos (if a = 0 then
    (if i = 0 then 5*n+2 else if i = 1 then 9*n+5 else 12*n+7)
  else
    (if i = 0 then 9*n+5 else if i = 1 then 12*n+7 else 5*n+3))

def companion (i : Fin 3) (k : Double n) (j : Fin 3) : Position n :=
  pos (if i = 0 then (if j = 1 then 4*n+3+k.val else 10*n+5-k.val)
    else if i = 1 then (if j = 0 then 6*n+4+k.val else 12*n+6-k.val)
    else (if j = 0 then 10*n+6+k.val else 12*n+6-k.val))

def spare (i j : Fin 3) : Position n :=
  pos (if i = 0 then (if j = 1 then 6*n+3 else 12*n+7)
    else if j = 0 then 4*n+2 else 7*n+4)

def setup (R : Residual n) : Data n :=
  ⟨special,fun _ => doubleEdge,companion,oddEdge,spare,R⟩

end ParticleLoss.RowPositions
