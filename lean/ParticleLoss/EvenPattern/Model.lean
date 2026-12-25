/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EvenJoin.Model
public import ParticleLoss.ShiftParity.Model

/-! # Translated rows around an even stem -/
@[expose] public section
noncomputable section

namespace ParticleLoss.EvenPattern
open Finset ParticleLoss.EvenJoin ParticleLoss.SlotCount
open ParticleLoss.FrameTests (Partitions listed)
open ParticleLoss.ShiftParity (shift total)
variable {n : Shape}

scoped instance width_ne (n : Shape) : NeZero (width n) := ⟨by unfold width; omega⟩

def parity (x : Position n) : Fin 2 := ⟨x.val % 2,Nat.mod_lt _ (by decide)⟩

/-- For a directed pair i,j the next group's shift determines which
list of odd edges at i is paired with edges at j. -/
def side (t : FullRow n) (i j : Fin 3) : Fin 2 :=
  if j = i+1 then parity (shift t (i+1)) else parity (shift t (i+1)) + 1

def Opposite (B : Finset (Position n)) : Prop :=
  ∃ a ∈ B, ∃ b ∈ B, parity a ≠ parity b

def pt (i : Fin 3) (x : Position n) : Ground n := .inr (i,x)

def meets (H : Pattern n) (a b c : Ground n) : Prop :=
  ∃ k B, H k B ∧ a ∈ B ∧ b ∈ B ∧ c ∈ B

structure Tests (H : Pattern n) : Prop where
  rows : ∀ k, Partitions (active k) (H k)
  pairs : ∀ i j : Fin 3, i ≠ j → ∀ x y, ∃ k, H k {pt i x, pt j y}
  stems : ∀ i j : Fin 3, i ≠ j → ∀ x y a, meets H (pt i x) (pt j y) (.inl a)
  double : ∀ i j : Fin 3, i ≠ j → ∀ x x' y, x ≠ x' → meets H (pt i x) (pt i x') (pt j y)
  across : ∀ f : Fin 3 → Position n, ∃ k B, H k B ∧ ∀ i, pt i (f i) ∈ B

abbrev Edge (n : Shape) := Finset (Position n)
abbrev Double (n : Shape) := Fin (2*n.k+1)
abbrev Factor (n : Shape) := Fin (4*n.k+2*n.h+5)
abbrev Place (n : Shape) := Fin (6*n.k+n.h+4)

structure Data (n : Shape) where
  special : Fin (stem n) → Fin 3 → Position n
  double : Fin 3 → Double n → Edge n
  companion : Fin 3 → Double n → Fin 3 → Position n
  odd : Fin 3 → Fin 2 → Fin n.k → Edge n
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
  opposite : ∀ i u k, Opposite (D.odd i u k)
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

def specialBlock (D : Data n) (t : FullRow n) (a : Fin (stem n)) : Finset (Ground n) :=
  insert (.inl a) (univ.image fun i => put t i (D.special a i))

def doubleBlock (D : Data n) (t : FullRow n) (i : Fin 3) (k : Double n) :
    Finset (Ground n) :=
  (D.double i k).image (put t i) ∪
    {(put t (i+1) (D.companion i k (i+1))), (put t (i+2) (D.companion i k (i+2)))}

def oddBlock (D : Data n) (t : FullRow n) (i j : Fin 3) (k : Fin n.k) :
    Finset (Ground n) :=
  (D.odd i (side t i j) k).image (put t i) ∪
    (D.odd j (side t j i) k).image (put t j)

def pairBlock (D : Data n) (t : FullRow n) (i j : Fin 3) : Finset (Ground n) :=
  {put t i (D.spare i j),put t j (D.spare j i)}

abbrev Tag (n : Shape) := Fin (stem n) ⊕ (Fin 3 × Double n) ⊕ (Fin 3 × Fin n.k) ⊕ Fin 3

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

end ParticleLoss.EvenPattern
