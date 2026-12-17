/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SevenOrders.Model
public import ParticleLoss.FiniteStart.Statements
import Mathlib.Tactic

/-! # A six-residue induction from seven eligible orders -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SevenOrders
open ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.FiniteStart
variable {v w s : ℕ}

theorem base2 : Extension 2 10 :=
  Subsystem.pair (by decide) ⟨21,_,Ten.resolution⟩

theorem base4 : Extension 4 14 :=
  ⟨_,_,_,_,StemChain.four_subsystem.1,AlignedSeeds.aligned_table.1,StemChain.four_subsystem.2⟩

theorem transfer {v w : ℕ} (hv : 2 ≤ v) (h : Three v) (e : Extension v w) : Three w :=
  ⟨Replacement.transitive hv h.1 e, Replacement.transitive hv h.2.1 e,
    Replacement.transitive hv h.2.2 e⟩

/-- The seventeen assertions suffice to start the induction. -/
theorem start (h : Seventeen) (v : ℕ) (hv : 34 ≤ v) (hu : v < 74) (hr : Needed v) :
    Three v := by
  obtain ⟨⟨h10,h16⟩,h38,h46,h50,⟨h14',h16'⟩,h62,h70⟩ := h
  have h14 : Extension 14 34 := StemChain.next_order (by decide) (by decide) 0 rfl base4
  have h34 : Three 34 := ⟨h10,h14,h16⟩
  have e10 : Extension 10 26 := StemChain.next_order (by decide) (by decide) 0 rfl base2
  have e26 : Extension 26 58 := StemChain.next_order (by decide) (by decide) 0 rfl e10
  unfold Needed at hr
  have cases : v = 34 ∨ v = 38 ∨ v = 46 ∨ v = 50 ∨ v = 58 ∨ v = 62 ∨ v = 70 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h34
  · exact h38
  · exact h46
  · exact h50
  · exact ⟨Replacement.transitive (by decide) e10 e26,h14',h16'⟩
  · exact h62
  · exact transfer (by decide) h34 h70

/-- With the embedding at sixteen, the three witnesses supply all six choices. -/
theorem supplies {v s : ℕ} (h8 : Extension 8 16) (h : Three v) (hs : Small s) :
    Extension s v := by
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Replacement.transitive (by decide) base2 h.1
  · exact Replacement.transitive (by decide) base4 h.2.1
  · exact Replacement.transitive (by decide) h8 h.2.2
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Every eligible order from seventy-four admits a smaller eligible predecessor. -/
theorem predecessor {w : ℕ} (hw : 74 ≤ w) (hr : Needed w) :
    ∃ v s k : ℕ, 34 ≤ v ∧ v < w ∧ Needed v ∧ Small s ∧
      v = 2*s+12*k+6 ∧ w = 3*v-2*s := by
  unfold Needed at *
  have cases : w%36 = 2 ∨ w%36 = 10 ∨ w%36 = 14 ∨ w%36 = 22 ∨ w%36 = 26 ∨ w%36 = 34 := by
    omega
  rcases cases with h|h|h|h|h|h
  · refine ⟨34+12*((w-74)/36),14,(w-74)/36,?_,?_,?_,by unfold Small; decide,?_,?_⟩ <;> omega
  · refine ⟨38+12*((w-82)/36),16,(w-82)/36,?_,?_,?_,by unfold Small; decide,?_,?_⟩ <;> omega
  · refine ⟨34+12*((w-86)/36),8,(w-86)/36+1,?_,?_,?_,by unfold Small; decide,?_,?_⟩ <;> omega
  · refine ⟨38+12*((w-94)/36),10,(w-94)/36+1,?_,?_,?_,by unfold Small; decide,?_,?_⟩ <;> omega
  · refine ⟨34+12*((w-98)/36),2,(w-98)/36+2,?_,?_,?_,by unfold Small; decide,?_,?_⟩ <;> omega
  · refine ⟨38+12*((w-106)/36),4,(w-106)/36+2,?_,?_,?_,by unfold Small; decide,?_,?_⟩ <;> omega

/-- All six embeddings hold separately at every eligible order from thirty-four. -/
theorem propagate (h8 : Extension 8 16) (h : Seventeen) (v : ℕ) (hv : 34 ≤ v)
    (hr : Needed v) (s : ℕ) (hs : Small s) : Extension s v := by
  induction v using Nat.strong_induction_on generalizing s with
  | h v ih =>
    by_cases hl : v < 74
    · exact SevenOrders.supplies h8 (start h v hv hl hr) hs
    obtain ⟨u,t,k,hu,huv,hur,ht,eq,eq'⟩ := SevenOrders.predecessor (by omega) hr
    have et : Extension t u := ih u huv hu hur t ht
    have ht2 : 2 ≤ t := by unfold Small at ht; omega
    have even : Even t := by rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have e := StemChain.next_order ht2 even k eq et
    rw [← eq'] at e
    exact Replacement.transitive (by omega) (ih u huv hu hur s hs) e

/-- These finite embedding hypotheses imply both design inputs in full. -/
theorem sufficient (h8 : Extension 8 16) (h : Seventeen) :
    AugmentedInput ∧ QuadrupleInput := by
  have ha : AugmentedInput := by
    intro v hv hr
    by_cases hu : v < 34
    · exact FirstRange.seeds (by omega) hr
    obtain ⟨_,k,_,D,_,hd,_⟩ := SevenOrders.propagate h8 h v (by omega) hr 2 (.inl rfl)
    exact ⟨k,D,hd⟩
  exact ⟨ha,FourDesigns.ordinary_of_augmented ha⟩

end ParticleLoss.SevenOrders
