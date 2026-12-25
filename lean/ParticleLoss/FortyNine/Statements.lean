/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FortyNine.Proof

@[expose] public section
noncomputable section

namespace ParticleLoss.FortyNine
open Finset Families Hanani
variable {q : ℕ}

theorem sizes : ∀ k x, data k x ≠ 0 → (Kirkman.cell data k x).card = 3 := by
  exact sizes_proof

theorem pairs : ∀ x y, x ≠ y → ∃! k, data k x ≠ 0 ∧ data k x = data k y := by
  exact pairs_proof

theorem omitted : ∀ k, (univ.filter fun x => data k x = 0).card =
    if k.val < 21 then 1 else 7 := by
  exact omitted_proof

theorem partition : Uniform (Nineteen.system data) 3 2 := by
  exact partition_proof

theorem code : Attains 3 (cubic (Nineteen.system data)) ∧ Optimal 49 3 25 := by
  exact code_proof

/-- The disjoint class partition required for the unrestricted code. -/
theorem partitions : HananiInput := by
  exact partitions_proof

/-- Theorem 6(i), including a decoder on the full stated range. -/
theorem three_particles (hq : 3 ≤ q) (hr : q % 6 = 1 ∨ q % 6 = 3)
    (h7 : q ≠ 7) (h13 : q ≠ 13) :
    ∃ D : Blocks q ((q+1)/2), Uniform D 3 2 ∧ Attains 3 (cubic D) ∧
      Optimal q 3 ((q+1)/2) := by
  exact three_particles_proof hq hr h7 h13

end ParticleLoss.FortyNine
