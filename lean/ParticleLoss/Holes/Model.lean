/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SquareFree.Model

/-! # Particle-hole conjugation in the ordered fermionic basis -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Holes
open Finset ParticleLoss.Nested
open scoped ComplexConjugate
variable {q N K : ℕ}

abbrev State (q : ℕ) := Finset (Fin q) → ℂ

def pairing (x y : State q) := ∑ B, x B * conj (y B)

/-- Sign for moving the distinguished fermion to the end. -/
def eps (B : Finset (Fin q)) (i : Fin q) := SquareFree.parity true B {i}

def removeMode (i : Fin q) (x : State q) : State q := fun B =>
  if i ∈ B then 0 else eps B i * x (insert i B)

def addMode (i : Fin q) (x : State q) : State q := fun B =>
  if i ∈ B then eps B i * x (B.erase i) else 0

def extend (x : Sector q N → ℂ) : State q := fun B =>
  if h : B.card = N then x ⟨B,h⟩ else 0

def twist (B : Finset (Fin q)) := ∏ i ∈ B, eps univ i

def holes (x : State q) : State q := fun B => twist B * x Bᶜ

def dual (W : Fin K → Sector q N → ℂ) (k : Fin K) (B : Sector q (q-N)) : ℂ :=
  holes (extend (W k)) B.val

def dualGram (q N : ℕ) (G : Sector q 1 → Sector q 1 → ℂ) (i j : Sector q 1) : ℂ :=
  ((if i = j then 1 else 0) - (N:ℂ)*G j i) / (↑(q-N:ℕ):ℂ)

end ParticleLoss.Holes
