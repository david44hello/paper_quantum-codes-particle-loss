/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Alignment.Model

/-! # Embedding a smaller resolution, with all its row labels -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Subsystem
open Finset ParticleLoss.Relabel ParticleLoss.Families ParticleLoss.FourDesigns
open ParticleLoss.Alignment (ClosedRows Seed)
variable {V W I J X R : Type} {s t v w : ℕ}

/-- Both point names and row labels map injectively, preserving every block. -/
def Within (C : Table V I) (D : Table W J) : Prop :=
  ∃ e : V ↪ W, ∃ f : I ↪ J, ∀ i B, C i B → D (f i) (B.map e)

/-- An augmented resolution of order v containing one of order s. -/
def Extension (s v : ℕ) : Prop :=
  ∃ t k, ∃ C : Blocks s t, ∃ D : Blocks v k, Augmented C ∧ Augmented D ∧ Within C D

def first (s : ℕ) (X : Type) : Finset (Fin s ⊕ X) :=
  univ.map Function.Embedding.inl

/-- The points on the left are covered internally on every row on the left. -/
def Ready (D : Table (Fin s ⊕ X) (Fin t ⊕ R)) : Prop :=
  Resolves D ∧ ClosedRows D (first s X) (first t R)

end ParticleLoss.Subsystem
