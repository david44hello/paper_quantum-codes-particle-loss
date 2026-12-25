/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Hanani.Seven

@[expose] public section
noncomputable section

namespace ParticleLoss.Hanani
open Finset Families Links
variable {q K : ℕ} {D : Blocks q K} {r : Fin K}

/-- The points in the remaining class correspond one-to-one to the
almost parallel classes, via their unique omissions. -/
theorem holes (h : Resolution D r) :
    ∃ f : Fin K → Fin q, (∀ k, k ≠ r → ¬ Through D 3 (f k) k) ∧
      Set.InjOn f {k | k ≠ r} ∧ ∀ i, Through D 3 i r ↔ ∃ k, k ≠ r ∧ f k = i := by
  exact holes_proof h

/-- The class sizes follow from the omission conditions alone. -/
theorem sizes (h : Resolution D r) :
    6 * classSize D r 3 + 1 = q ∧
      ∀ k, k ≠ r → 3 * classSize D k 3 + 1 = q := by
  exact sizes_proof h

/-- The positive existence statement implies the weaker input to Theorem 6(i). -/
theorem forget_sizes (input : ExistenceInput) : HananiInput := by
  exact forget_sizes_proof input

/-- Exact class sizes for the triple system used by the decoder,
given the published design existence result. -/
theorem realize (input : ExistenceInput) (hq : 3 ≤ q) (res : q % 6 = 1)
    (h7 : q ≠ 7) (h13 : q ≠ 13) :
    ∃ K, ∃ D : Blocks q K, ∃ r, Resolution D r ∧
      6 * classSize D r 3 + 1 = q ∧
      (∀ k, k ≠ r → 3 * classSize D k 3 + 1 = q) ∧ Attains 3 (cubic D) := by
  exact realize_proof input hq res h7 h13

/-- No Hanani system exists at order seven. -/
theorem seven : ¬ Present 7 := by
  exact seven_proof

end ParticleLoss.Hanani
