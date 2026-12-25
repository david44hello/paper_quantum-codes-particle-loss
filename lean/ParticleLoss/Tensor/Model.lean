/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Ordered.Model

/-! # Occupation states as ordered tensor entries

A string is a list of mode labels in tensor-factor order. The coefficient
of a symmetric occupation on each of its distinct strings is the reciprocal
square root of their multinomial count. Square-free strings carry the
inversion sign only in the alternating sector.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.Tensor
open Finset Nested SquareFree Ordered
open scoped ComplexConjugate
variable {q N t : ℕ}

abbrev StringOf (q : ℕ) := List (Fin q)

def inversions : StringOf q → ℕ
  | [] => 0
  | i :: L => crossings {i} L.toFinset + inversions L

def orient (fermion : Bool) (L : StringOf q) : ℂ :=
  if fermion then (-1 : ℂ)^inversions L else 1

def symmetric (v : Boson.Occ q N → ℂ) (L : StringOf q) : ℂ :=
  scale N.factorial * (Real.sqrt (multiplicity (L : Multiset (Fin q)) : ℝ) : ℂ) *
    extendBoson v L

def squareFree (fermion : Bool) (v : Sector q N → ℂ) (L : StringOf q) : ℂ :=
  if L.Nodup then scale N.factorial * orient fermion L * extendSquare v L.toFinset else 0

/-- Each pair gives the ket and bra labels of one tensor position.
Permuting this one list moves the two strings by the same permutation. -/
def cross (x y : StringOf q → ℂ) (P : List (Fin q × Fin q)) : ℂ :=
  x (P.map Prod.fst) * conj (y (P.map Prod.snd))

end ParticleLoss.Tensor
