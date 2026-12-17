/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SmallGroups.Recursion

@[expose] public section
noncomputable section

namespace ParticleLoss.SmallGroups
open Finset Kirkman GroupDesign
variable {X G I : Type}

theorem four : Design Prod.fst fourBlock ∧ ∀ i, (fourBlock i).card = 4 := by
  exact four_proof

theorem five : Design Prod.fst fiveBlock ∧ ∀ i, (fiveBlock i).card = 4 := by
  exact five_proof

theorem twenty_one : Table twentyOne := by
  exact twenty_one_proof

/-- The first four induction cases, on three, nine, fifteen and twenty-one points. -/
theorem base : K 0 ∧ K 1 ∧ K 2 ∧ K 3 := by
  exact base_proof

/-- Capping the five triples of the second ingredient supplies order 33. -/
theorem thirty_three : K 5 := by
  exact thirty_three_proof

/-- No additional local design existence assumptions are needed. -/
theorem recurse [Fintype X] [DecidableEq G] {g : X → G} {B : I → Finset X}
    (h : Design g B) (sizes : ∀ i, (B i).card = 4 ∨ (B i).card = 5)
    (hs : ∀ a, K (fiber g a).card) : K (Fintype.card X) := by
  exact recurse_proof h sizes hs

/-- Applying the same recursive construction to the fifteen-point ingredient. -/
theorem ninety_three : K 15 := by
  exact ninety_three_proof

end ParticleLoss.SmallGroups
