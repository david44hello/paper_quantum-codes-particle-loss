/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Transversal.Interval

@[expose] public section
noncomputable section

namespace ParticleLoss.Transversal
open Finset GroupDesign
variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R]

theorem incidence (S : Finset R) {a : Fin 4 → R} (ha : slopes a) :
    Design (index S) (blocks S a) := by
  exact incidence_proof S ha

theorem size (S : Finset R) (a : Fin 4 → R) (p : R × R) :
    (blocks S a p).card = 4 ∨ (blocks S a p).card = 5 := by
  exact size_proof S a p

theorem counts (S : Finset R) :
    Fintype.card (Points S) = 4*Fintype.card R+S.card ∧
    (fiber (index S) none).card = S.card ∧
    ∀ i, (fiber (index S) (some i)).card = Fintype.card R := by
  exact counts_proof S

/-- Recursion on a full interval of orders by truncating one group. -/
theorem interval {a : Fin 4 → R} (ha : slopes a) {t : ℕ} (ht : t ≤ Fintype.card R)
    (full : K (Fintype.card R)) (last : K t) : K (4*Fintype.card R+t) := by
  exact interval_proof ha ht full last

end ParticleLoss.Transversal
