/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Bound.Model
public import Mathlib.Data.Sym.Card

@[expose] public section
noncomputable section

namespace ParticleLoss.Boson
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

/-- Bosonic occupation vectors as multisets of mode labels. -/
abbrev Occ (q n : ℕ) := Sym (Fin q) n

/-- The number of ways of selecting particles of the specified modes. -/
def ways (B Z : Multiset (Fin q)) : ℕ :=
  ∏ i, (B.count i).choose (Z.count i)

def coeff (n m : ℕ) (B T : Multiset (Fin q)) : ℂ :=
  (Real.sqrt (ways B T : ℝ) : ℂ) * scale (n.choose m)

/-- Remove Z from B, leaving T. The coefficient includes the factorial
for repeated occupation in every mode. -/
def cut (q n m r : ℕ) (Z : Occ q r) : Matrix (Occ q m) (Occ q n) ℂ :=
  Matrix.of fun T B => if Z.toMultiset + T.toMultiset = B.toMultiset then
    coeff n m B.toMultiset T.toMultiset else 0

/-- The two output indices represent the survivor and the environment.
This is independent of the chosen code. -/
def splitLoss (q N t : ℕ) : Split (Occ q N) (Occ q (N-t)) (Occ q t) :=
  fun v Y T => ∑ B, cut q N t (N-t) Y T B * v B

def ratio (q n m r : ℕ) : ℝ := ((q+n-1).choose r : ℝ) / n.choose m

end ParticleLoss.Boson
