/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SortedDesign.Model

/-! # Augmented resolutions on arbitrary finite point and label types -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Relabel
open Finset ParticleLoss.Families ParticleLoss.SortedDesign
variable {V W I J : Type} {q : ℕ}

abbrev Table (V I : Type) := I → Finset V → Prop

def Once (D : Table V I) (b t : ℕ) : Prop :=
  ∀ S : Finset V, S.card = t → ∃! p : I × Finset V, D p.1 p.2 ∧ p.2.card = b ∧ S ⊆ p.2

structure Resolves (D : Table V I) : Prop where
  size : ∀ i B, D i B → B.card = 4 ∨ B.card = 2
  row : ∀ i x, ∃! B, D i B ∧ x ∈ B
  quads : Once D 4 3
  pairs : Once D 2 2

def transport (e : V ≃ W) (f : I ≃ J) (D : Table V I) : Table W J :=
  fun j B => D (f.symm j) (e.symm.finsetCongr B)

end ParticleLoss.Relabel
