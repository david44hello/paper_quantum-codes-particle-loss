/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Damping.Model
public import ParticleLoss.SquareFree.Model
public import Mathlib.Data.Finset.Sort

/-! # Ordered annihilations on occupation vectors

The operators are evaluated at the survivor occupation. To determine
the input amplitude each step restores the removed mode, multiplying
by the corresponding occupation coefficient. The leftmost operator
is evaluated first at the output, so it acts last on the input.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.Ordered
open Finset Nested SquareFree
open scoped ComplexConjugate
variable {q N t : ℕ}

abbrev Fock (q : ℕ) := Multiset (Fin q) → ℂ
abbrev Binary (q : ℕ) := Finset (Fin q) → ℂ

def extendBoson (v : Boson.Occ q N → ℂ) : Fock q :=
  fun B => if h : B.card = N then v (Sym.mk B h) else 0

def extendSquare (v : Sector q N → ℂ) : Binary q :=
  fun B => if h : B.card = N then v ⟨B,h⟩ else 0

/-- The annihilator at mode i has weight √(nᵢ+1) at output n. -/
def bose (v : Fock q) : List (Fin q) → Fock q
  | [] => v
  | i :: rest => fun Y =>
    (Real.sqrt ((Y.count i + 1 : ℕ) : ℝ) : ℂ) * bose v rest (i ::ₘ Y)

/-- Right contraction counts the occupied labels larger than i.
A second copy of i is impossible in either square-free sector. -/
def square (fermion : Bool) (v : Binary q) : List (Fin q) → Binary q
  | [] => v
  | i :: rest => fun Y => if i ∈ Y then 0 else
      parity fermion Y {i} * square fermion v rest (insert i Y)

def multiplicity (E : Multiset (Fin q)) : ℕ := ∏ i, (E.count i).factorial

def boseImage (v : Boson.Occ q N → ℂ) (E : Boson.Occ q t) (Y : Boson.Occ q (N-t)) : ℂ :=
  bose (extendBoson v) E.toMultiset.toList Y.toMultiset

def squareImage (fermion : Bool) (v : Sector q N → ℂ) (E : Sector q t)
    (Y : Sector q (N-t)) : ℂ :=
  square fermion (extendSquare v) E.val.sort Y.val

end ParticleLoss.Ordered
