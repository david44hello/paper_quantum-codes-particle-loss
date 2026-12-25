/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiOrders.Reduction

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiOrders
open Finset Hanani HananiGlue GroupDesign KirkmanOrders
variable {n q t : ℕ}

theorem basic : H 0 ∧ H 3 ∧ H 12 ∧ H 15 ∧ H 27 := by
  exact basic_proof

theorem interval (hq : Usable q) : Interval q := by
  exact interval_proof hq

/-- Two successive inflations avoid an order-thirteen input. -/
theorem sixty_six (h : H 6) : H 66 := by
  exact sixty_six_proof h

theorem locate (hn : 16 ≤ n) (skip : n ∉ small) (h27 : n ≠ 27) (h66 : n ≠ 66) :
    ∃ q t, Usable q ∧ 3 ≤ q ∧ (t = 0 ∨ 3 ≤ t) ∧ t ≤ q ∧ q < n ∧ n = 4*q+t := by
  exact locate_proof hn skip h27 h66

theorem induction (cases : ∀ i ∈ small, H i) (hn : 3 ≤ n) : H n := by
  exact induction_proof cases hn

/-- The full positive existence theorem is equivalent to existence at
the listed indices. This equivalence does not assume the cited theorem. -/
theorem reduction : ExistenceInput ↔ ∀ i ∈ small, H i := by
  exact reduction_proof

end ParticleLoss.HananiOrders
