/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Alignment.Model
public import ParticleLoss.FrameTests.Model

/-! # Three copies that share four rows and four points -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FourJoin
open Finset ParticleLoss.Relabel ParticleLoss.Alignment ParticleLoss.SlotCount
open ParticleLoss.StemGlue
variable {n : ℕ}

def width (n : ℕ) := 12*n+10
abbrev Position (n : ℕ) := Fin (width n)
abbrev Partial (n : ℕ) := Fin (4*n+7) × Fin (6*n+5)
abbrev FullRow (n : ℕ) := Position n × Position n
abbrev Ground (n : ℕ) := Fin 4 ⊕ (Fin 3 × Position n)
abbrev Index (n : ℕ) := Rows (Fin 3) (Partial n) (FullRow n)
abbrev Pattern (n : ℕ) := Table (Ground n) (Index n)
abbrev Copy (n : ℕ) := Table (Fin 4 ⊕ Position n) (Fin 4 ⊕ Partial n)
abbrev Whole (n : ℕ) := Table (Ground n) (Fin 4 ⊕ Index n)

def piece (X : Type) [Fintype X] (i : Fin 3) : Finset (Fin 4 ⊕ (Fin 3 × X)) :=
  univ.disjSum (univ.map (Tripling.fiber i))

def active (k : Index n) : Finset (Ground n) :=
  (hole (piece (Position n)) k)ᶜ

def external (A : Finset (Ground n)) : Prop := ¬ Inside (piece (Position n)) A

def FrameAt (n : ℕ) : Prop :=
  ∃ H : Pattern n, CoversAll H active external

def place (i : Fin 3) : (Fin 4 ⊕ Position n) ↪ Ground n :=
  Function.Embedding.sumMap (Function.Embedding.refl _) (Tripling.fiber i)

def row (i : Fin 3) : (Fin 4 ⊕ Partial n) → Fin 4 ⊕ Index n
  | .inl j => .inl j
  | .inr k => .inr (.inl (i,k))

def combine (D : Copy n) (H : Pattern n) : Whole n := fun a B =>
  (∃ i k C, D k C ∧ row i k = a ∧ C.map (place i) = B) ∨
  (∃ k, H k B ∧ Sum.inr k = a)

end ParticleLoss.FourJoin
