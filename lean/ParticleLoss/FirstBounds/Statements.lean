/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FirstBounds.Proof

@[expose] public section
noncomputable section

namespace ParticleLoss.FirstBounds
open Finset Families FourDesigns ThreeRates FourRates
variable {q : ℕ}

theorem unrestricted (hq : 2 ≤ q) (hu : q < 70) (he : Even q) (hd : ¬ 3 ∣ q) :
    Witness q := by
  exact unrestricted_proof hq hu he hd

theorem ordinary_orders (hu : q < 140) (hr : q % 12 = 4 ∨ q % 12 = 8) :
    AllCodes q ∧ ExactAt q 4 1 (q.choose 3 / q) := by
  exact ordinary_orders_proof hu hr

theorem estimates (hq : 4 ≤ q) (hu : q ≤ 143) : Estimate q := by
  exact estimates_proof hq hu

end ParticleLoss.FirstBounds
