/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiDevelopment.Resolution

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiDevelopment
open Finset Families Hanani
variable {A C I : Type} [AddCommGroup A] [Fintype A] [Fintype C] [Fintype I]
variable {f : I → Point C A → ℕ} {r : Point C A → ℕ}

theorem pairs (h : Valid f r) (p q : Point C A) (ne : p ≠ q) :
    ∃! j, together (row f r j) p q := by
  exact pairs_proof h p q ne

theorem sizes (h : Valid f r) (j : Label I A) : triples (row f r j) := by
  exact sizes_proof h j

theorem omission (h : Valid f r) (j : Label I A) (hj : j ≠ none) :
    ∃! p, row f r j p = 0 := by
  exact omission_proof h j hj

theorem resolution (h : Valid f r) :
    Present (2 * (Fintype.card I * Fintype.card A) + 1) := by
  exact resolution_proof h

end ParticleLoss.HananiDevelopment
