/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FrameCount.Model

/-! # Rows and crossing configurations in the three-group frame -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FrameTests
open Finset ParticleLoss.Tripling ParticleLoss.FrameCount ParticleLoss.SlotCount
variable {V I : Type} {n : ℕ}

structure Partitions (X : Finset V) (P : Finset V → Prop) : Prop where
  size : ∀ B, P B → B.card = 4 ∨ B.card = 2
  support : ∀ B, P B → B ⊆ X
  row : ∀ x ∈ X, ∃! B, P B ∧ x ∈ B

def listed (A : I → Finset V) (B : Finset V) : Prop := ∃ i, A i = B

def pt (i : Fin 3) (x : Position n) : Ground n := .inr (i,x)

def meets (H : Pattern n) (a b c : Ground n) : Prop :=
  ∃ k B, H k B ∧ a ∈ B ∧ b ∈ B ∧ c ∈ B

structure Tests (H : Pattern n) : Prop where
  rows : ∀ k, Partitions (active k) (H k)
  pairs : ∀ i j : Fin 3, i ≠ j → ∀ x y, ∃ k, H k {pt i x, pt j y}
  stems : ∀ i j : Fin 3, i ≠ j → ∀ x y a, meets H (pt i x) (pt j y) (.inl a)
  double : ∀ i j : Fin 3, i ≠ j → ∀ x x' y, x ≠ x' → meets H (pt i x) (pt i x') (pt j y)
  across : ∀ f : Fin 3 → Position n, ∃ k B, H k B ∧ ∀ i, pt i (f i) ∈ B

end ParticleLoss.FrameTests
