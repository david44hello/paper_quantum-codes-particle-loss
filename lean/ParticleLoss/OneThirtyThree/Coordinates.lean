/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.OneThirtyThree.Model
import Mathlib.Tactic

/-! # Coordinate inversions for the five-group design -/
@[expose] public section
noncomputable section

namespace ParticleLoss.OneThirtyThree
open Finset GroupDesign Hanani HananiGlue
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem binary_pair_proof (i j x z : Fin 4) (hne : i ≠ j) :
    ∃! b : Binary, i ≠ b.1 ∧ j ≠ b.1 ∧ binary b i = x ∧ binary b j = z := by
  rw [Fintype.existsUnique_iff_card_one]
  revert i j x z
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem ternary_pair_proof (i j k : Fin 4) (y w : Fin 3) (hne : i ≠ j) :
    ∃! p : Pair3, ternary k p i = y ∧ ternary k p j = w := by
  rw [Fintype.existsUnique_iff_card_one]
  revert i j k y w
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem mixed_proof (f : Special) (i x : Fin 4) (y : Fin 3) :
    ∃! a : Fin 4 × Fin 4, i ≠ a.1 ∧ binary (a.1,f.1,a.2) i = x ∧
      ternary a.1 f.2 i = y := by
  rw [Fintype.existsUnique_iff_card_one]
  revert f i x y
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem counts_proof : Fintype.card Site = 66 ∧ (fiber index none).card = 18 ∧
    ∀ i, (fiber index (some i)).card = 12 := by
  decide +kernel

end ParticleLoss.OneThirtyThree
