/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Thirteen.Obstruction

@[expose] public section
noncomputable section

namespace ParticleLoss.Thirteen
open Finset Families Hanani
variable {K : ℕ} {D : Blocks 13 K} {r : Fin K}

/-- Two disjoint collections of four disjoint triples, with different
omissions and no repeated pair, have just two possible intersection tables. -/
theorem normal (R C : Fin 13 → Fin 5) (hR : Profile R) (hC : Profile C)
    (sep : ∀ i, R i ≠ 4 ∨ C i ≠ 4) (inj : Function.Injective fun i => (R i, C i)) :
    ∃ (t : Bool) (p : Equiv.Perm (Fin 13)), ∀ i j,
      (R (p i) = R (p j) ↔ (place t i).1 = (place t j).1) ∧
      (C (p i) = C (p j) ↔ (place t i).2 = (place t j).2) := by
  exact normal_proof R C hR hC sep inj

/-- Normal form for any two of the six almost parallel classes. -/
theorem paired (h : Resolution D r) {a b : Fin K} (ha : a ≠ r) (hb : b ≠ r) (ne : a ≠ b) :
    ∃ (t : Bool) (p : Equiv.Perm (Fin 13)), ∀ i j, i ≠ j →
      (Together D a (p i) (p j) ↔ (place t i).1 = (place t j).1) ∧
      (Together D b (p i) (p j) ↔ (place t i).2 = (place t j).2) := by
  exact paired_proof h ha hb ne

/-- The design obstruction at order thirteen. -/
theorem thirteen : ¬ Present 13 := by
  exact thirteen_proof

end ParticleLoss.Thirteen
