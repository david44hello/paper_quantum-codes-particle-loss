/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FrameTests.Model
public import ParticleLoss.ShiftParity.Model

/-! # A template for partial rows and translated full rows -/
@[expose] public section
noncomputable section

namespace ParticleLoss.RowPattern
open Finset ParticleLoss.Tripling ParticleLoss.ShiftParity ParticleLoss.FrameCount
open ParticleLoss.FrameTests
open scoped ParticleLoss.ShiftParity
variable {n : ℕ}

abbrev Edge (n : ℕ) := Finset (Position n)
abbrev Double (n : ℕ) := Fin (2*n+1)
abbrev Factor (n : ℕ) := Fin (4*n+5)
abbrev Place (n : ℕ) := Fin (6*n+4)

structure Data (n : ℕ) where
  special : Fin 2 → Fin 3 → Position n
  double : Fin 3 → Double n → Edge n
  companion : Fin 3 → Double n → Fin 3 → Position n
  odd : Fin 3 → Fin 2 → Fin n → Edge n
  spare : Fin 3 → Fin 3 → Position n
  rest : Fin 3 → Factor n → Place n → Edge n

def vector (D : Data n) (i : Fin 3) (k : Double n) (x : Position n) (j : Fin 3) :=
  if j = i then x else D.companion i k j

def shifted (e : Edge n) (z : Position n) : Edge n := e.image (· + z)

def Takes (e : Edge n) (x y : Position n) := ∃ z, x ∈ shifted e z ∧ y ∈ shifted e z

structure Good (D : Data n) : Prop where
  doubles : ∀ i k, (D.double i k).card ≤ 2
  odds : ∀ i u k, (D.odd i u k).card ≤ 2
  factors : ∀ i f k, (D.rest i f k).card ≤ 2
  opposite : ∀ i u k, ShiftParity.Opposite (D.odd i u k)
  full : ∀ i x, (∃ a, D.special a i = x) ∨ (∃ k, x ∈ D.double i k) ∨
    (∃ j, j ≠ i ∧ ∃ k, D.companion j k i = x) ∨
    (∃ u k, x ∈ D.odd i u k) ∨ (∃ j, j ≠ i ∧ D.spare i j = x)
  partials : ∀ i f x, ∃ k, x ∈ D.rest i f k
  sums : ∀ z, (∃ a, total (D.special a) = z) ∨
    (∃ i k, ∃ x ∈ D.double i k, total (vector D i k x) = z)
  edges : ∀ i x y, x ≠ y → (∃ k, Takes (D.double i k) x y) ∨
    (∃ u k, Takes (D.odd i u k) x y) ∨
    (∃ f k, x ∈ D.rest i f k ∧ y ∈ D.rest i f k)

def imageEdge (i : Fin 3) (A : Edge n) : Finset (Ground n) := A.image (pt i)

def put (t : FullRow n) (i : Fin 3) (x : Position n) : Ground n :=
  pt i (x + shift t i)

def specialBlock (D : Data n) (t : FullRow n) (a : Fin 2) : Finset (Ground n) :=
  insert (.inl a) (univ.image fun i => put t i (D.special a i))

def doubleBlock (D : Data n) (t : FullRow n) (i : Fin 3) (k : Double n) :
    Finset (Ground n) :=
  (D.double i k).image (put t i) ∪
    {(put t (i+1) (D.companion i k (i+1))), (put t (i+2) (D.companion i k (i+2)))}

def oddBlock (D : Data n) (t : FullRow n) (i j : Fin 3) (k : Fin n) :
    Finset (Ground n) :=
  (D.odd i (side t i j) k).image (put t i) ∪
    (D.odd j (side t j i) k).image (put t j)

def pairBlock (D : Data n) (t : FullRow n) (i j : Fin 3) : Finset (Ground n) :=
  {put t i (D.spare i j),put t j (D.spare j i)}

abbrev Tag (n : ℕ) := Fin 2 ⊕ (Fin 3 × Double n) ⊕ (Fin 3 × Fin n) ⊕ Fin 3

def fullCell (D : Data n) (t : FullRow n) : Tag n → Finset (Ground n)
  | .inl a => specialBlock D t a
  | .inr (.inl (i,k)) => doubleBlock D t i k
  | .inr (.inr (.inl (i,k))) => oddBlock D t i (i+1) k
  | .inr (.inr (.inr i)) => pairBlock D t i (i+1)

def partialCell (D : Data n) (i : Fin 3) (f : Factor n) (s k : Place n) :
    Finset (Ground n) :=
  imageEdge (i+1) (D.rest (i+1) f k) ∪ imageEdge (i+2) (D.rest (i+2) f (k+s))

def pattern (D : Data n) : Pattern n
  | .inl (i,f,s) => listed (partialCell D i f s)
  | .inr t => listed (fullCell D t)

end ParticleLoss.RowPattern
