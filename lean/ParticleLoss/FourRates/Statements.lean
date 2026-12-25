/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FourRates.Proof

@[expose] public section
noncomputable section

namespace ParticleLoss.FourRates
open Finset Nested Progression Rates FourDesigns ThreeRates
variable {q u K : ℕ}

theorem ordinary (hq : 4 ≤ q) (hd : Ordinary q) :
    ExactAt q 4 1 (q.choose 3 / q) := by
  exact ordinary_proof hq hd

theorem envelope (hu : 4 ≤ u) (huq : u ≤ q) (hd : Ordinary u) (kind : Kind) :
    ∃ J, optimum q 4 1 kind J ∧ 0 < J ∧
      (u-1)*(u-2) ≤ 6*J ∧ 6*J ≤ (q+1)*(q+2) := by
  exact envelope_proof hu huq hd kind

theorem window (hu : 4 ≤ u) (huq : u ≤ q) (hgap : q-u ≤ 7)
    (hd : Ordinary u) : Estimate q := by
  exact window_proof hu huq hgap hd

theorem nearby (hq : 4 ≤ q) :
    ∃ u, 4 ≤ u ∧ u ≤ q ∧ q-u ≤ 7 ∧ (u % 12 = 4 ∨ u % 12 = 8) := by
  exact nearby_proof hq

theorem from_family (hu : 2 ≤ u) (hf : TriplingSeries.Family u) (g : ℕ) :
    let v := u*2^(g+1)
    ExactAt v 4 1 (v.choose 3 / v) ∧ ∀ r : ℕ, r ≤ 7 → Estimate (v+r) := by
  exact from_family_proof hu hf g

theorem all_orders (input : Families.QuadrupleInput) :
    (∀ q, q % 12 = 4 ∨ q % 12 = 8 → ExactAt q 4 1 (q.choose 3 / q)) ∧
    ∀ q, 4 ≤ q → Estimate q := by
  exact all_orders_proof input

end ParticleLoss.FourRates
