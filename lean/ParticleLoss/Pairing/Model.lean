/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Families.Model
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.EquivFin

/-! # Pairing two copies of a complete graph -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Pairing
open Finset ParticleLoss.Families
variable {q K L : ℕ}

abbrev Side (q : ℕ) := Finset (Fin q)

abbrev Cross (q L : ℕ) := Fin L → Side q → Side q → Prop

/-- Mixed quadruples outside the diagonal. Each row covers both
copies of the points, and a pair on either side with an outside
singleton on the other picks out one row and one opposite edge. -/
structure Crossed (F : Cross q L) : Prop where
  shape : ∀ j A B, F j A B → A.card = 2 ∧ B.card = 2 ∧ Disjoint A B
  left : ∀ j x, ∃! p : Side q × Side q, F j p.1 p.2 ∧ x ∈ p.1
  right : ∀ j x, ∃! p : Side q × Side q, F j p.1 p.2 ∧ x ∈ p.2
  pairLeft : ∀ A : Side q, A.card = 2 → ∀ y ∉ A, ∃! p : Fin L × Side q, F p.1 A p.2 ∧ y ∈ p.2
  pairRight : ∀ B : Side q, B.card = 2 → ∀ x ∉ B, ∃! p : Fin L × Side q, F p.1 p.2 B ∧ x ∈ p.2

end ParticleLoss.Pairing
