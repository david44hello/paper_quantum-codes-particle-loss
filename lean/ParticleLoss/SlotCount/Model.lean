/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Relabel.Model
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Counting the pair and triple targets in a partition -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SlotCount
open Finset ParticleLoss.Relabel
variable {V I : Type}

abbrev Subsets (V : Type) (k : ℕ) := {A : Finset V // A.card = k}
abbrev Target (V : Type) := Subsets V 3 ⊕ (Σ A : Subsets V 2, ↥A.val)

def points : Target V → Finset V
  | .inl A => A.val
  | .inr p => p.1.val

abbrev Slot (X : I → Finset V) := Σ i : I, ↥(X i)

def Covers (D : Table V I) (E : Finset V → Prop) (b t : ℕ) : Prop :=
  ∀ A : Finset V, A.card = t → E A → ∃ i B, D i B ∧ B.card = b ∧ A ⊆ B

def Exact (D : Table V I) (E : Finset V → Prop) (b t : ℕ) : Prop :=
  ∀ A : Finset V, A.card = t →
    ((∀ i B, D i B → B.card = b → A ⊆ B → E A) ∧
    (E A → ∃! p : I × Finset V, D p.1 p.2 ∧ p.2.card = b ∧ A ⊆ p.2))

structure CoversAll (D : Table V I) (X : I → Finset V) (E : Finset V → Prop) : Prop where
  size : ∀ i B, D i B → B.card = 4 ∨ B.card = 2
  support : ∀ i B, D i B → B ⊆ X i
  row : ∀ i, ∀ x ∈ X i, ∃! B, D i B ∧ x ∈ B
  quads : Covers D E 4 3
  pairs : Covers D E 2 2

end ParticleLoss.SlotCount
