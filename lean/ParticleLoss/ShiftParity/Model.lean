/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Tripling.Model

/-! # Balanced shifts and the two lists of odd edges -/
@[expose] public section
noncomputable section

namespace ParticleLoss.ShiftParity
open Finset ParticleLoss.Tripling
variable {X : Type} [AddCommGroup X] {n : ℕ}

scoped instance width_ne (n : ℕ) : NeZero (width n) := ⟨by unfold width; omega⟩

def shift (t : X × X) (i : Fin 3) : X :=
  if i = 0 then t.1 else if i = 1 then t.2 else -(t.1+t.2)

def total (a : Fin 3 → X) := a 0 + a 1 + a 2

def parity (x : Position n) : Fin 2 := ⟨x.val % 2,Nat.mod_lt _ (by decide)⟩

/-- For a directed pair i,j the next group's shift determines which
list of odd edges at i is paired with edges at j. -/
def side (t : FullRow n) (i j : Fin 3) : Fin 2 :=
  if j = i+1 then parity (shift t (i+1)) else parity (shift t (i+1)) + 1

def Opposite (B : Finset (Position n)) : Prop :=
  ∃ a ∈ B, ∃ b ∈ B, parity a ≠ parity b

end ParticleLoss.ShiftParity
