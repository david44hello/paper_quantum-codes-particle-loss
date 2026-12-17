/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.GroupDesign.Model

/-! # Partial rows for a triple system with one common point -/

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiFrame
open Finset Kirkman KirkmanGlue Starter GroupDesign
variable {X G I : Type} {g : X → G} {L : I → Finset X}

abbrev Rows (X : Type) := System (Point X) X

def outside (g : X → G) (i : X) : Point X → Prop
  | none => False
  | some (_,x) => g x ≠ g i

/-- A row indexed by i omits the whole group of i and infinity.
Pairs from distinct groups have exactly one labelled occurrence. -/
structure Frame (g : X → G) (D : Rows X) : Prop where
  size : ∀ i B, D i B → B.card = 3
  support : ∀ i B, D i B → ∀ x ∈ B, outside g i x
  row : ∀ i x, outside g i x → ∃! B, D i B ∧ x ∈ B
  distinct : ∀ i B, D i B → ∀ b c x y, some (b,x) ∈ B → some (c,y) ∈ B →
    g x = g y → (b,x) = (c,y)
  cross : ∀ b c x y, g x ≠ g y →
    ∃! p : X × Finset (Point X), D p.1 p.2 ∧ some (b,x) ∈ p.2 ∧ some (c,y) ∈ p.2

def trim (A : I → Rows X) : Rows X :=
  fun i B => B ≠ center i ∧ ∃ j, A j i B

end ParticleLoss.HananiFrame
