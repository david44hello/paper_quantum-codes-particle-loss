/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.TenInTwentyTwo.Model
public import ParticleLoss.SevenOrders.Statements
import Mathlib.Tactic

/-! # From the concrete subsystem to two infinite families -/
@[expose] public section
noncomputable section

namespace ParticleLoss.TenInTwentyTwo
open Finset ParticleLoss.Families ParticleLoss.Subsystem ParticleLoss.SortedDesign
open ParticleLoss.TriplingSeries ParticleLoss.SevenOrders

set_option maxHeartbeats 10000000 in
/-- The entire large table passes the size and sorted incidence tests. -/
theorem checked : Good color := by
  unfold Good
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
/-- The aligned ten-point table occurs on the first ten points and first twenty-one rows. -/
theorem inside : Within (Ten.classes Seventy.color) (Ten.classes color) := by
  let e := Fin.castLEEmb (show 10 ≤ 22 by decide)
  let f := Fin.castLEEmb (show 21 ≤ 91 by decide)
  have cells : ∀ i x, (Ten.cell Seventy.color i x).map e =
      Ten.cell color (f i) (e x) := by
    unfold e f
    decide +kernel
  refine ⟨e,f,?_⟩
  rintro i _ ⟨x,rfl⟩
  exact ⟨e x,cells i x⟩

/-- Existence of the two resolved systems with the indicated embedding. -/
theorem extension : Extension 10 22 := by
  exact ⟨_,_,_,_,Seventy.table.1,SortedDesign.sorted color checked,inside⟩

/-- Through the two embeddings of twenty-two we obtain ten inside fifty and sixty-two. -/
theorem larger : Extension 10 50 ∧ Extension 10 62 := by
  have e50 : Extension 22 50 :=
    StemChain.next_order (by decide) (by decide) 0 rfl EightInTwentyTwo.extension
  have e2 : Extension 2 22 :=
    Subsystem.pair (by decide) (FirstRange.seeds (by decide) (by decide))
  have e62 : Extension 22 62 := StemChain.next_order (by decide) (by decide) 1 rfl e2
  exact ⟨Replacement.transitive (by decide) extension e50,
    Replacement.transitive (by decide) extension e62⟩

/-- Two unrestricted families with decoders and their positive square-free doublings. -/
theorem families (j : ℕ) : Family (40*2^j-30) ∧ Family (52*2^j-42) := by
  exact ⟨StemChain.families (s := 10) (by decide) (by decide) 2 larger.1 j,
    StemChain.families (s := 10) (by decide) (by decide) 3 larger.2 j⟩

/-- The second steps reach two additional orders without any input hypothesis. -/
theorem examples : Family 130 ∧ Family 166 := by
  exact TenInTwentyTwo.families 2

/-- These fifteen extension hypotheses and the independent binary embedding suffice. -/
theorem sufficient (h8 : Extension 8 16) (h : Fifteen) :
    AugmentedInput ∧ QuadrupleInput := by
  obtain ⟨h34,h38,h46,h50,h58,h62,h70⟩ := h
  exact SevenOrders.sufficient h8 ⟨h34,h38,h46,⟨larger.1,h50⟩,h58,⟨larger.2,h62⟩,h70⟩

end ParticleLoss.TenInTwentyTwo
