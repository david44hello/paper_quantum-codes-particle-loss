/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EvenPattern.Model

/-! # An interval of triples for the stem and the remaining edge distances -/
@[expose] public section
noncomputable section

namespace ParticleLoss.EvenPositions
open Finset ParticleLoss.EvenJoin ParticleLoss.EvenPattern
open ParticleLoss.ShiftParity (total)
variable {n : Shape}

abbrev Residual (n : Shape) := Fin 3 → Factor n → Place n → Edge n

def pos (v : ℕ) : Position n :=
  ⟨v % width n,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))⟩

def doubleEdge (k : Double n) : Edge n :=
  {pos k.val, pos (if k.val = 2*n.k then 4*n.k+1 else 4*n.k-k.val)}

def omitted (n : Shape) (i : Fin 3) := if i = 0 then 2*n.k else n.k

def index {p : ℕ} (i : Fin 3) (u : Fin 2) (k : Fin p) :=
  if u = 0 then k.val else if i = 0 then p+k.val else p+1+k.val

def low (n : Shape) (i : Fin 3) :=
  if i = 0 then 4*n.k+2+stem n else if i = 1 then 6*n.k+3+stem n else 4*n.k+2

def high (n : Shape) (i : Fin 3) :=
  if i = 0 then 10*n.k+3+stem n else if i = 1 then 10*n.k+4+stem n else 8*n.k+3

def oddEdge (i : Fin 3) (u : Fin 2) (k : Fin n.k) : Edge n :=
  {pos (low n i + index i u k),pos (high n i - index i u k)}

def special (a : Fin (stem n)) (i : Fin 3) : Position n :=
  pos (if i = 0 then 4*n.k+2+a.val else if i = 1 then 4*n.k+1+stem n-a.val
    else 10*n.k+5+a.val)

def companion (i : Fin 3) (k : Double n) (j : Fin 3) : Position n :=
  pos (if i = 0 then (if j = 1 then 4*n.k+2+stem n+k.val else 10*n.k+4-k.val)
    else if i = 1 then (if j = 0 then 6*n.k+3+stem n+k.val else 12*n.k+5+stem n-k.val)
    else (if j = 0 then 10*n.k+5+stem n+k.val else 12*n.k+5+stem n-k.val))

def spare (i j : Fin 3) : Position n :=
  pos (if i = 0 then (if j = 1 then 6*n.k+2+stem n else 10*n.k+4+stem n)
    else if i = 1 then (if j = 2 then 7*n.k+3+stem n else 9*n.k+4+stem n)
    else (if j = 0 then 5*n.k+2 else 7*n.k+3))

def setup (R : Residual n) : Data n :=
  ⟨special,fun _ => doubleEdge,companion,oddEdge,spare,R⟩

abbrev Batch (n : Shape) := Fin (n.k+1)

def diameter (n : Shape) := 6*n.k+n.h+4
def evenStep {p : ℕ} (k : Fin (p+1)) := 4*p+2+2*k.val
def oddStep {p : ℕ} (i : Fin 3) (k : Fin (p+1)) :=
  if i = 0 ∧ k.val < p then 2*k.val+1 else 4*p+3+2*k.val

def Remaining (n : Shape) (i : Fin 3) (d : ℕ) : Prop :=
  (6*n.k+4 ≤ d ∧ d ≤ diameter n) ∨
    (∃ k : Batch n, d = evenStep k) ∨ (∃ k : Batch n, d = oddStep i k)

def Matched (R : Residual n) (i : Fin 3) (x y : Position n) : Prop :=
  ∃ f k, x ∈ R i f k ∧ y ∈ R i f k

end ParticleLoss.EvenPositions
