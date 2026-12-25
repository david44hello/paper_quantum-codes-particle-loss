/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FiniteStart.Model
public import ParticleLoss.Seventy.Statements
public import ParticleLoss.Replacement.Statements
import Mathlib.Tactic

/-! # Strong induction using separate extensions into each predecessor -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FiniteStart
open ParticleLoss.Subsystem ParticleLoss.FourDesigns ParticleLoss.Families
variable {v w a : ℕ}

/-- The two independent witnesses suffice for every representative. -/
theorem supplies {v s : ℕ} (h : Both v) (hs : Stem s) : Extension s v := by
  have e2 : Extension 2 10 := Subsystem.pair (by decide) ⟨21,_,Ten.resolution⟩
  have e4 : Extension 4 14 :=
    ⟨_,_,_,_,StemChain.four_subsystem.1,AlignedSeeds.aligned_table.1,StemChain.four_subsystem.2⟩
  have e10 : Extension 10 26 := StemChain.next_order (s := 2) (v := 10) (by decide) (by decide) 0 rfl e2
  have e14 : Extension 14 34 := StemChain.next_order (s := 4) (v := 14) (by decide) (by decide) 0 rfl e4
  have h10 := Replacement.transitive (by decide) e10 h.1
  have h14 := Replacement.transitive (by decide) e14 h.2
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Replacement.transitive (by decide) e2 h10
  · exact Replacement.transitive (by decide) e4 h14
  · exact h10
  · exact h14
  · exact h.1
  · exact h.2

theorem residues (hw : 218 ≤ w) (hr : Needed w) :
    ∃ s k : ℕ, Stem s ∧ w = 4*s+18+36*k := by
  unfold Needed at hr
  have h : w%36 = 2 ∨ w%36 = 10 ∨ w%36 = 14 ∨ w%36 = 22 ∨ w%36 = 26 ∨ w%36 = 34 := by
    omega
  rcases h with h|h|h|h|h|h
  · refine ⟨14,(w-74)/36,by unfold Stem; decide,by omega⟩
  · refine ⟨34,(w-154)/36,by unfold Stem; decide,by omega⟩
  · refine ⟨26,(w-122)/36,by unfold Stem; decide,by omega⟩
  · refine ⟨10,(w-58)/36,by unfold Stem; decide,by omega⟩
  · refine ⟨2,(w-26)/36,by unfold Stem; decide,by omega⟩
  · refine ⟨4,(w-34)/36,by unfold Stem; decide,by omega⟩

/-- For every target above the window a smaller predecessor suffices. -/
theorem predecessor {a w : ℕ} (ha : 74 ≤ a) (hw : 3*a-4 ≤ w) (hr : Needed w) :
    ∃ v, a ≤ v ∧ v < w ∧ Needed v ∧ (Both v → Both w) := by
  obtain ⟨s,k,hs,eq⟩ := residues (by omega) hr
  let v := 2*s+12*k+6
  have ha' : a ≤ v := by
    unfold v
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hlt : v < w := by unfold v; omega
  have hres : Needed v := by
    unfold Needed v
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  refine ⟨v,ha',hlt,hres,?_⟩
  intro h
  have he : Even s := by rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hl : 2 ≤ s := by rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have step := StemChain.next_order hl he k rfl (supplies h hs)
  have eq' : 3*v-2*s = w := by unfold v; omega
  change Extension v (3*v-2*s) at step
  rw [eq'] at step
  exact ⟨Replacement.transitive (by omega) h.1 step,Replacement.transitive (by omega) h.2 step⟩

/-- The finite interval implies both embeddings at every larger required order. -/
theorem propagate {a : ℕ} (ha : 74 ≤ a) (h : Window a) :
    ∀ v : ℕ, a ≤ v → Needed v → Both v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv hr
    by_cases hu : v < 3*a-4
    · exact h v hv hu hr
    obtain ⟨u,hlo,hlt,hu',step⟩ := predecessor ha (by omega : 3*a-4 ≤ v) hr
    exact step (ih u hlt hlo hu')

/-- A variable finite sufficient condition, with just augmentation below its start. -/
theorem sufficient {a : ℕ} (ha : 74 ≤ a) (h : Window a)
    (hl : ∀ v : ℕ, 2 < v → v < a → Needed v → Aug v) :
    AugmentedInput := by
  intro v hv hr
  by_cases hu : v < a
  · exact hl v hv hu hr
  obtain ⟨_,m,_,D,_,hd,_⟩ := (propagate ha h v (by omega) hr).1
  exact ⟨m,D,hd⟩

/-- Conditional on the two embeddings at each required order from 86 through 253,
the entire four-particle design input follows. -/
theorem finite_start (h : Window 86) : AugmentedInput ∧ QuadrupleInput := by
  have h0 : AugmentedInput := by
    apply sufficient (by decide) h
    intro v hv hu hr
    unfold Needed at hr
    exact FirstRange.initial (Seventy.bounded (by omega) hu
      (even_iff_two_dvd.mpr (by omega)) (by omega))
  exact ⟨h0,FourDesigns.ordinary_of_augmented h0⟩

end ParticleLoss.FiniteStart
