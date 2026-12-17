/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Number.Model
public import ParticleLoss.Boson.Statements

/-! # Creation and occupation vectors in an arbitrary mode basis -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Occupation
open Finset Matrix ParticleLoss.Boson ParticleLoss.Number
open scoped ComplexConjugate ComplexOrder
variable {q n : ℕ}

abbrev Sector (q n : ℕ) := Occ q n → ℂ

/-- The one-mode creation with the common factor √(n+1) divided out.
It is the adjoint of the one-particle split on a pure tensor. -/
def create (v : Sector q 1) (x : Sector q n) : Sector q (n+1) :=
  lifted (cut q (n+1) 1 n) v *ᵥ x

/-- A choice of one member and the remaining multiset. -/
def peel (s : Occ q (n+1)) : Fin q × Occ q n :=
  let h := Sym.exists_eq_cons_of_succ s
  (h.choose, h.choose_spec.choose)

/-- Products of creations on the vacuum. The order-independence theorem
allows any member of an occupation to be created last. -/
def word (b : Fin q → Sector q 1) : (n : ℕ) → Occ q n → Sector q n
  | 0, _ => fun _ => 1
  | n+1, s => create (b (peel s).1) (word b n (peel s).2)

/-- Occupations containing at least one of the selected modes. -/
def meets (S : Finset (Fin q)) (s : Occ q n) : Prop := ∃ i ∈ S, i ∈ s

/-- Joint span of the ranges for the selected modes. -/
def joint (b : Fin q → Sector q 1) (S : Finset (Fin q)) (n : ℕ) :
    Submodule ℂ (Sector q (n+1)) :=
  ⨆ i ∈ S, LinearMap.range (number (n+1) (cut q (n+1) 1 n) (b i)).mulVecLin

end ParticleLoss.Occupation
