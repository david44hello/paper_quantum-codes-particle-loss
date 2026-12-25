/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Relabel.Model
public import ParticleLoss.Fourteen.Model

/-! # Four shared points and four closed rows -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Alignment
open Finset ParticleLoss.Relabel ParticleLoss.Families ParticleLoss.FourDesigns
variable {V W I J X R : Type} {v : ℕ}

/-- In each row of T the points of S are partitioned by blocks inside S. -/
def ClosedRows (D : Table V I) (S : Finset V) (T : Finset I) : Prop :=
  ∀ i ∈ T, ∀ x ∈ S, ∃ B, D i B ∧ x ∈ B ∧ B ⊆ S

/-- Four closed rows on the same four points. In a resolution these
rows use the four-set and its three perfect matchings. -/
def Aligned (D : Table V I) : Prop :=
  ∃ S : Finset V, ∃ T : Finset I, S.card = 4 ∧ T.card = 4 ∧ ClosedRows D S T

def Seed (v : ℕ) : Prop :=
  ∃ k, ∃ D : Blocks v k, Augmented D ∧ Aligned D

def firstFour (X : Type) : Finset (Fin 4 ⊕ X) := univ.map Function.Embedding.inl

def Prepared (D : Table (Fin 4 ⊕ X) (Fin 4 ⊕ R)) : Prop :=
  Resolves D ∧ ClosedRows D (firstFour X) (firstFour R)

end ParticleLoss.Alignment
