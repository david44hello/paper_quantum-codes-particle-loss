/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Links.Model

/-! # Almost parallel classes in a Steiner triple system -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Hanani
open Finset Families Links
variable {q K : ℕ} {D : Blocks q K} {r : Fin K}

/-- The label r designates the remaining partial parallel class.
Every other class covers all points except one. -/
structure Resolution (D : Blocks q K) (r : Fin K) : Prop where
  sts : Uniform D 3 2
  count : 2 * K = q + 1
  almost : ∀ k, k ≠ r → ∃! i, ¬ Through D 3 i k

def Present (q : ℕ) : Prop :=
  ∃ K, ∃ D : Blocks q K, ∃ r, Resolution D r

/-- Vanstone et al., Hanani triple systems, Israel J. Math. 83 (1993),
305–319, DOI 10.1007/BF02784058. Refereed. Positive existence only,
retaining the almost parallel classes used by the decoder. -/
def ExistenceInput : Prop :=
  ∀ v : ℕ, 3 ≤ v → v % 6 = 1 → v ≠ 7 → v ≠ 13 → Present v

end ParticleLoss.Hanani
