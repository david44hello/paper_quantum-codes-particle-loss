/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Bound.Model
public import ParticleLoss.Nested.Model

@[expose] public section
noncomputable section

namespace ParticleLoss.SquareFree
open Finset Matrix Nested ParticleLoss.Bound
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

/-- The parity needed to concatenate the occupied modes of Z before those of T. -/
def crossings (Z T : Finset (Fin q)) : ℕ :=
  ((Z ×ˢ T).filter fun p => p.2 < p.1).card

def parity (fermion : Bool) (Z T : Finset (Fin q)) : ℂ :=
  if fermion then (-1 : ℂ) ^ crossings Z T else 1

/-- Remove Z, leaving T. The order is Z first and T second.
In the application n = r + m, so a union of size n is disjoint. -/
def cut (q n m r : ℕ) (fermion : Bool) (Z : Sector q r) :
    Matrix (Sector q m) (Sector q n) ℂ :=
  Matrix.of fun T B => if Z.val ∪ T.val = B.val then
    parity fermion Z.val T.val * scale (n.choose m) else 0

def ratio (q n m r : ℕ) : ℝ := ((q-m).choose r : ℝ) / n.choose m

end ParticleLoss.SquareFree
