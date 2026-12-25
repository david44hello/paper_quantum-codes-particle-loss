/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Subsystem.Model
public import ParticleLoss.FrameTests.Model

/-! # Three groups with an even number of shared points -/
@[expose] public section
noncomputable section

namespace ParticleLoss.EvenJoin
open Finset ParticleLoss.Relabel ParticleLoss.Subsystem ParticleLoss.SlotCount
open ParticleLoss.StemGlue

/-- The odd number is 2k+1 and the even stem has size 2h+2. -/
structure Shape where
  k : ℕ
  h : ℕ

variable {n : Shape} {t : ℕ}

def stem (n : Shape) := 2*n.h+2
def width (n : Shape) := 12*n.k+2*n.h+8
abbrev Position (n : Shape) := Fin (width n)
abbrev Partial (n : Shape) := Fin (4*n.k+2*n.h+5) × Fin (6*n.k+n.h+4)
abbrev FullRow (n : Shape) := Position n × Position n
abbrev Ground (n : Shape) := Fin (stem n) ⊕ (Fin 3 × Position n)
abbrev Index (n : Shape) := Rows (Fin 3) (Partial n) (FullRow n)
abbrev Pattern (n : Shape) := Table (Ground n) (Index n)
abbrev Copy (n : Shape) (t : ℕ) := Table (Fin (stem n) ⊕ Position n) (Fin t ⊕ Partial n)
abbrev Whole (n : Shape) (t : ℕ) := Table (Ground n) (Fin t ⊕ Index n)

def piece (n : Shape) (i : Fin 3) : Finset (Ground n) :=
  univ.disjSum (univ.map (Tripling.fiber i))

def active (k : Index n) : Finset (Ground n) :=
  (hole (piece n) k)ᶜ

def external (A : Finset (Ground n)) : Prop := ¬ Inside (piece n) A

def FrameAt (n : Shape) : Prop :=
  ∃ H : Pattern n, CoversAll H active external

def place (i : Fin 3) : (Fin (stem n) ⊕ Position n) ↪ Ground n :=
  Function.Embedding.sumMap (Function.Embedding.refl _) (Tripling.fiber i)

def row (i : Fin 3) : (Fin t ⊕ Partial n) → Fin t ⊕ Index n
  | .inl j => .inl j
  | .inr k => .inr (.inl (i,k))

def combine (D : Copy n t) (H : Pattern n) : Whole n t := fun a B =>
  (∃ i k C, D k C ∧ row i k = a ∧ C.map (place i) = B) ∨
  (∃ k, H k B ∧ Sum.inr k = a)

end ParticleLoss.EvenJoin
