/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.ThreeRates.Proof

@[expose] public section
noncomputable section

namespace ParticleLoss.ThreeRates
open Finset Nested Progression Rates
open scoped ComplexConjugate
variable {q u N t K : ℕ}

theorem exact_design (D : Design q N t K) : ExactAt q N t K := by
  exact exact_design_proof D

theorem bounds (ht : 1 ≤ t) (hh : 2*t < N) (hu : N ≤ u) (huq : u ≤ q)
    (D : Design u N t K) (kind : Kind) :
    ∃ J, optimum q N t kind J ∧ K ≤ J ∧ J * dim q t kind ≤ dim q (N-t) kind := by
  exact bounds_proof ht hh hu huq D kind

theorem progression (hq : 3 ≤ q) (hm : Nat.ModEq (modulus 3) q 3) :
    ExactAt q 3 1 ((q-1)/2) := by
  exact progression_proof hq hm

theorem envelope (hq : 3 ≤ q) (kind : Kind) :
    ∃ J, optimum q 3 1 kind J ∧ 0 < J ∧ q ≤ 2*J+6 ∧ 2*J ≤ q+1 := by
  exact envelope_proof hq kind

theorem all_integers (hq : 3 ≤ q) (kind : Kind) :
    ∃ J, optimum q 3 1 kind J ∧ 0 < J ∧ 0 < leading q 3 1 ∧
      |(J : ℝ) / leading q 3 1 - 1| ≤ 6 / (q : ℝ) := by
  exact all_integers_proof hq kind

end ParticleLoss.ThreeRates
