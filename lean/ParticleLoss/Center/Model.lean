/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Directions.Model

/-! # Translation classes of zero-sum occupations

The mode labels are an arbitrary enumeration of a finite additive group.
Zero sums and translations count repeated labels with multiplicity.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.Center
open Finset Boson Directions
variable {q N n : ℕ} {G : Type} [AddCommGroup G]

/-- Degree three in exponent three, or degree four in exponent two. -/
def Geometry (G : Type) [AddCommGroup G] (N : ℕ) : Prop :=
  (N = 3 ∧ ∀ x : G, x+x = -x) ∨ (N = 4 ∧ ∀ x : G, x+x = 0)

def move (e : Fin q ≃ G) (a : G) (i : Fin q) : Fin q := e.symm (e i + a)

def shift (e : Fin q ≃ G) (a : G) (B : Occ q n) : Occ q n :=
  Sym.map (move e a) B

def charge (e : Fin q ≃ G) (B : Occ q n) : G :=
  (B.toMultiset.map e).sum

abbrev Rows (e : Fin q ≃ G) (N : ℕ) :=
  {Y : Occ q (N-1) // charge e Y = 0}

/-- The lost mode completing a survivor to a zero-sum parent. -/
def missing (e : Fin q ≃ G) (Y : Occ q n) : Fin q :=
  e.symm (-charge e Y)

def label (e : Fin q ≃ G) (N : ℕ) (p : Rows e N × Fin q) : Occ q (N-1) :=
  shift e (e p.2) p.1.val

end ParticleLoss.Center
