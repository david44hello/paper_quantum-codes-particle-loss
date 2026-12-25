/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.KirkmanGlue.Model
public import Mathlib.Data.Fintype.Prod

/-! # Group-divisible designs for Kirkman systems -/

@[expose] public section
noncomputable section

namespace ParticleLoss.GroupDesign
open Finset Kirkman KirkmanGlue
variable {X Y G I : Type}

/-- Every pair of points from different groups is in a unique
block. No block contains two distinct points from one group. -/
structure Design (g : X → G) (B : I → Finset X) : Prop where
  separate : ∀ i x y, x ∈ B i → y ∈ B i → g x = g y → x = y
  cross : ∀ x y, g x ≠ g y → ∃! i, x ∈ B i ∧ y ∈ B i

def fiber [Fintype X] [DecidableEq G] (g : X → G) (a : G) : Finset X :=
  univ.filter fun x => g x = a

/-- The same new point extends every group, including empty ones. -/
def cap [Fintype X] [DecidableEq G] (g : X → G) (B : I → Finset X) :
    G ⊕ I → Finset (Option X)
  | .inl a => insertNone (fiber g a)
  | .inr i => (B i).map Function.Embedding.some

def Four (g : X → G) : Prop :=
  ∃ I : Type, ∃ B : I → Finset X, Design g B ∧ ∀ i, (B i).card = 4

def Tile (X : Type) : Prop := Four (Prod.fst : X × Fin 3 → X)

def K (n : ℕ) := ExistsAt (6*n+3)

end ParticleLoss.GroupDesign
