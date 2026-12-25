/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FourPattern.Model

/-! # Explicit intervals and residual steps for four shared points -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FourPositions
open Finset ParticleLoss.FourJoin ParticleLoss.FourPattern
open ParticleLoss.ShiftParity (total)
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

def special (a : Fin 4) (i : Fin 3) : Position n :=
  pos (if a = 0 then
    (if i = 0 then 5*n+2 else if i = 1 then 9*n+5 else 12*n+7)
  else if a = 1 then
    (if i = 0 then 9*n+5 else if i = 1 then 12*n+7 else 5*n+3)
  else if a = 2 then
    (if i = 0 then 12*n+8 else 7*n+4)
  else
    (if i = 0 then 6*n+3 else 4*n+2))

def companion (i : Fin 3) (k : Double n) (j : Fin 3) : Position n :=
  pos (if i = 0 then (if j = 1 then 4*n+3+k.val else 10*n+5-k.val)
    else if i = 1 then (if j = 0 then 6*n+4+k.val else 12*n+6-k.val)
    else (if j = 0 then 10*n+6+k.val else 12*n+6-k.val))

def spare (i j : Fin 3) : Position n :=
  pos (if j = i+1 then (if i = 0 then 12*n+7 else 12*n+8) else 12*n+9)

def setup (R : Residual n) : Data n :=
  ⟨special,fun _ => doubleEdge,companion,oddEdge,spare,R⟩

abbrev Batch (n : ℕ) := Fin (n+1)

def diameter (n : ℕ) := 6*n+5
def evenStep (k : Batch n) := 4*n+2+2*k.val
def oddStep (i : Fin 3) (k : Batch n) :=
  if i = 0 then (if k.val = n then 4*n+3 else 2*k.val+1)
  else 4*n+3+2*k.val

def Remaining (n : ℕ) (i : Fin 3) (d : ℕ) : Prop :=
  d = diameter n ∨ d = 6*n+4 ∨ (∃ k : Batch n, d = evenStep k) ∨ (∃ k : Batch n, d = oddStep i k)

def Matched (R : Residual n) (i : Fin 3) (x y : Position n) : Prop :=
  ∃ f k, x ∈ R i f k ∧ y ∈ R i f k

end ParticleLoss.FourPositions
