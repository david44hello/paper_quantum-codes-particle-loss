/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.OneThirtyThree.Proof

@[expose] public section
noncomputable section

namespace ParticleLoss.OneThirtyThree
open Finset GroupDesign Hanani HananiGlue

theorem binary_pair (i j x z : Fin 4) (hne : i ≠ j) :
    ∃! b : Binary, i ≠ b.1 ∧ j ≠ b.1 ∧ binary b i = x ∧ binary b j = z := by
  exact binary_pair_proof i j x z hne

theorem ternary_pair (i j k : Fin 4) (y w : Fin 3) (hne : i ≠ j) :
    ∃! p : Pair3, ternary k p i = y ∧ ternary k p j = w := by
  exact ternary_pair_proof i j k y w hne

theorem mixed (f : Special) (i x : Fin 4) (y : Fin 3) :
    ∃! a : Fin 4 × Fin 4, i ≠ a.1 ∧ binary (a.1,f.1,a.2) i = x ∧
      ternary a.1 f.2 i = y := by
  exact mixed_proof f i x y

theorem incidence : Design index cells ∧ ∀ l, (cells l).card = 4 := by
  exact incidence_proof

theorem counts : Fintype.card Site = 66 ∧ (fiber index none).card = 18 ∧
    ∀ i, (fiber index (some i)).card = 12 := by
  exact counts_proof

theorem system : H 22 := by
  exact system_proof

theorem reduction : ExistenceInput ↔ H 8 := by
  exact reduction_proof

end ParticleLoss.OneThirtyThree
