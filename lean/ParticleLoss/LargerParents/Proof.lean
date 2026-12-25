/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.LargerParents.Model
public import ParticleLoss.TwoCorners.Statements
import Mathlib.Tactic

/-! # Carrying the three embeddings past the exceptional orders -/
@[expose] public section
noncomputable section

namespace ParticleLoss.LargerParents
open ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.FourDesigns
open ParticleLoss.ThirteenInputs (Holds)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem checked_proof : ThirteenInputs.check targets start certificate = true := by
  decide +kernel

/-- The first ten starting pairs are proved independently of the eleven requests. -/
private theorem base : Holds ThirteenInputs.initial := by
  intro p hp
  simp only [ThirteenInputs.initial,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact AlternateParents.four_in_ten
  · exact SevenOrders.base2
  · exact SevenOrders.base4
  · exact TwoCorners.extensions.1
  · exact TenInTwentyTwo.extension
  · exact EightInTwentyTwo.extension
  · exact AlternateParents.first26.1
  · exact AlternateParents.first26.2
  · exact TenInTwentyTwo.larger.1
  · exact TenInTwentyTwo.larger.2

/-- Two of the other starting pairs come from the same table on thirty-four points. -/
private theorem finite_targets (h : Holds requests) : Holds targets := by
  apply ThirteenInputs.sound targets start certificate checked_proof
  intro p hp
  simp only [start,List.mem_append,or_assoc] at hp
  rcases hp with hp|hp|hp
  · exact base p hp
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact TwoCorners.extensions.2.2
    · exact TwoCorners.extensions.2.1
    · exact Decade.extensions.1
  · exact h p hp

private theorem boundary_three (h : Holds targets) {v : ℕ} (hv : v ∈ boundary) :
    SevenOrders.Three v := by
  refine ⟨h (10,v) ?_,h (14,v) ?_,h (16,v) ?_⟩ <;>
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨v,hv,by simp⟩))

private theorem initial_boundary {v : ℕ} (hv : 34 ≤ v) (hu : v < 74)
    (hr : FiniteStart.Needed v) (he : v ∉ exceptions) : v ∈ boundary := by
  unfold FiniteStart.Needed at hr
  have hn : v ≠ 38 ∧ v ≠ 58 := by
    constructor <;> rintro rfl <;> exact he (by decide)
  have cases : v = 34 ∨ v = 46 ∨ v = 50 ∨ v = 62 ∨ v = 70 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> decide

/-- No step out of an exceptional order can skip the checked boundary. -/
private theorem next_boundary {v s k : ℕ} (he : v ∈ exceptions) (hs : SevenOrders.Small s)
    (eq : v = 2*s+12*k+6) : 3*v-2*s ∈ exceptions ∨ 3*v-2*s ∈ boundary := by
  have check : (exceptions.all fun a => ([2,4,8,10,14,16] : List ℕ).all fun b =>
      decide ((a-2*b)%12 = 6 → 3*a-2*b ∈ exceptions ∨ 3*a-2*b ∈ boundary)) = true := by
    decide +kernel
  simp only [List.all_eq_true,decide_eq_true_eq] at check
  have hm : s ∈ ([2,4,8,10,14,16] : List ℕ) := by
    simpa only [SevenOrders.Small,List.mem_cons,List.not_mem_nil,or_false] using hs
  exact check v he s hm (by omega)

theorem propagate_proof (h : Holds requests) (v : ℕ) (hv : 34 ≤ v)
    (hr : FiniteStart.Needed v) (he : v ∉ exceptions) : SevenOrders.Three v := by
  have hb (w : ℕ) (hw : w ∈ boundary) : SevenOrders.Three w :=
    boundary_three (finite_targets h) hw
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases hu : v < 74
    · exact hb v (initial_boundary hv hu hr he)
    obtain ⟨u,s,k,hl,huv,hur,hs,eq,hw⟩ := SevenOrders.predecessor (by omega) hr
    by_cases hx : u ∈ exceptions
    · have hy := next_boundary hx hs eq
      rw [← hw] at hy
      exact hb v (hy.resolve_left he)
    have ht := ih u huv hl hur hx
    have e := SevenOrders.supplies TwoCorners.extensions.1 ht hs
    have hs2 : 2 ≤ s := by unfold SevenOrders.Small at hs; omega
    have hes : Even s := by rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have step := StemChain.next_order hs2 hes k eq e
    rw [← hw] at step
    exact SevenOrders.transfer (by omega) ht step

theorem ten_proof (h : Holds requests) (v : ℕ) (hv : 34 ≤ v)
    (hr : FiniteStart.Needed v) : Extension 10 v := by
  by_cases he : v ∈ exceptions
  · exact finite_targets h (10,v)
      (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨v,he,rfl⟩)))
  exact (propagate_proof h v hv hr he).1

theorem sufficient_proof (h : Holds requests) : AugmentedInput ∧ QuadrupleInput := by
  have ha : AugmentedInput := by
    intro v hv hr
    by_cases hl : v < 34
    · exact FirstRange.seeds (by omega) hr
    exact AlternateParents.outer (ten_proof h v (by omega) hr)
  exact ⟨ha,FourDesigns.ordinary_of_augmented ha⟩

end ParticleLoss.LargerParents
