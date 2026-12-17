/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SlotCount.Model
public import Mathlib.Algebra.Group.Fin.Basic

/-! # Certificates for cyclic rows on two copies of a finite group -/
@[expose] public section
noncomputable section

namespace ParticleLoss.OrbitCert
open Finset ParticleLoss.Relabel ParticleLoss.SlotCount
variable {p r s : ℕ} [NeZero p]

abbrev Point (p : ℕ) := Fin 2 × Fin p
abbrev Label (p r s : ℕ) := (Fin r × Fin p) ⊕ Fin s
abbrev Color (p r s : ℕ) := (Fin r ⊕ Fin s) → Point p → ℕ

def shift (a : Fin p) (x : Point p) : Point p := (x.1,x.2+a)

def row : Label p r s → Fin r ⊕ Fin s
  | .inl (k,_) => .inl k
  | .inr j => .inr j

def offset : Label p r s → Fin p
  | .inl (_,a) => a
  | .inr _ => 0

def value (u : Color p r s) (l : Label p r s) (x : Point p) :=
  u (row l) (shift (offset l) x)

def cell (f : Point p → ℕ) (x : Point p) : Finset (Point p) :=
  univ.filter (fun y => f y = f x)

def table (u : Color p r s) : Table (Point p) (Label p r s) :=
  fun l B => ∃ x, cell (value u l) x = B

def GoodSizes (u : Color p r s) : Prop :=
  ∀ k x, (cell (u k) x).card = 4 ∨ (cell (u k) x).card = 2

def PairHit (u : Color p r s) (x y : Point p) (l : Label p r s) : Prop :=
  value u l y = value u l x ∧ (cell (u (row l)) (shift (offset l) x)).card = 2

def TripleHit (u : Color p r s) (i : Fin 2) (y z : Point p) (l : Fin r × Fin p) : Prop :=
  value u (.inl l) y = value u (.inl l) (i,0) ∧
  value u (.inl l) z = value u (.inl l) (i,0)

def Fits (p r s : ℕ) : Prop :=
  (r*p+s)*(2*p) = (2*p).choose 3 + 2*(2*p).choose 2

structure Certified (u : Color p r s) : Prop where
  count : Fits p r s
  sizes : GoodSizes u
  pairs : ∀ x y, x ≠ y → ∃ l, PairHit u x y l
  triples : ∀ i y z, (i,0) ≠ y → (i,0) ≠ z → y ≠ z → ∃ l, TripleHit u i y z l

end ParticleLoss.OrbitCert
