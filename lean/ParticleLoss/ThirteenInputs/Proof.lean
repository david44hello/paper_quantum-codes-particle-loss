/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.ThirteenInputs.Data
public import ParticleLoss.AlternateParents.Statements
import Mathlib.Tactic

/-! # Soundness and application of the finite embedding certificate -/
@[expose] public section
noncomputable section

namespace ParticleLoss.ThirteenInputs
open ParticleLoss.Subsystem ParticleLoss.FourDesigns ParticleLoss.Families
open ParticleLoss.FiniteStart ParticleLoss.SevenOrders

theorem one_step {s v t : ℕ} {seen : List Link} (h : Holds seen)
    (ok : legal seen s v t = true) : Extension s v := by
  unfold legal at ok
  split at ok
  · simp only [Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at ok
    obtain ⟨⟨hl,hp,hb,hg,rfl⟩,hm⟩ := ok
    have prev : Extension t s := h (t,s) hm
    exact StemChain.next_order hl (even_iff_two_dvd.mpr (by omega)) ((s-2*t)/12)
      (by omega) prev
  · simp only [Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at ok
    obtain ⟨⟨ht,hst⟩,htv⟩ := ok
    exact Replacement.transitive ht (h (s,t) hst) (h (t,v) htv)

/-- Every accepted list uses only growth and transitivity from its inputs. -/
theorem sound (goal seen : List Link) (steps : List Command)
    (ok : check goal seen steps = true) (h : Holds seen) : Holds goal := by
  induction steps generalizing seen with
  | nil =>
    simp only [check,List.all_eq_true,List.contains_iff_mem] at ok
    exact fun p hp => h p (ok p hp)
  | cons cmd rest ih =>
    obtain ⟨s,v,t⟩ := cmd
    rw [check,Bool.and_eq_true] at ok
    apply ih _ ok.2
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact one_step h ok.1
    · exact h p hp

theorem start_links (h8 : Extension 8 16) (h : Holds requests) : Holds (initial ++ requests) := by
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact AlternateParents.four_in_ten
    · exact SevenOrders.base2
    · exact SevenOrders.base4
    · exact h8
    · exact TenInTwentyTwo.extension
    · exact EightInTwentyTwo.extension
    · exact AlternateParents.first26.1
    · exact AlternateParents.first26.2
    · exact TenInTwentyTwo.larger.1
    · exact TenInTwentyTwo.larger.2
  · exact h p hp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem checked : check targets (initial ++ requests) certificate = true := by
  decide +kernel

/-- The finite targets follow from the thirteen requests and the binary embedding. -/
theorem finite_targets (h8 : Extension 8 16) (h : Holds requests) : Holds targets := by
  exact sound _ _ _ checked (start_links h8 h)

/-- Every permitted child of a weak order belongs to one of the two checked lists. -/
theorem covered {v s k : ℕ} (hv : v ∈ weak) (hs : SevenOrders.Small s)
    (eq : v = 2*s+12*k+6) : 3*v-2*s ∈ weak ∨ 3*v-2*s ∈ strong := by
  have test : (weak.all fun a => ([2,4,8,10,14,16] : List ℕ).all fun b =>
      decide ((a-2*b)%12 = 6 → 3*a-2*b ∈ weak ∨ 3*a-2*b ∈ strong)) = true := by
    decide +kernel
  simp only [List.all_eq_true,decide_eq_true_eq] at test
  have hm : s ∈ ([2,4,8,10,14,16] : List ℕ) := by
    simpa only [SevenOrders.Small,List.mem_cons,List.not_mem_nil,or_false] using hs
  exact test v hv s hm (by omega)

theorem at_strong (h : Holds targets) {v : ℕ} (hv : v ∈ strong) : Three v := by
  refine ⟨h (10,v) ?_,h (14,v) ?_,h (16,v) ?_⟩ <;>
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨v,hv,by simp⟩))

theorem first {v : ℕ} (hv : 34 ≤ v) (hu : v < 74) (hr : Needed v) (he : v ∉ weak) :
    v ∈ strong := by
  unfold Needed at hr
  have hn : v ≠ 38 ∧ v ≠ 58 := by
    constructor <;> rintro rfl <;> exact he (by decide)
  have cases : v = 34 ∨ v = 46 ∨ v = 50 ∨ v = 62 ∨ v = 70 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> decide

/-- The finite targets guarantee all three embeddings outside the weak list. -/
theorem propagate (h8 : Extension 8 16) (h : Holds targets) (v : ℕ) (hv : 34 ≤ v)
    (hr : Needed v) (he : v ∉ weak) : Three v := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases hu : v < 74
    · exact at_strong h (first hv hu hr he)
    obtain ⟨u,s,k,hl,huv,hu',hs,eq,hw⟩ := SevenOrders.predecessor (by omega) hr
    by_cases hx : u ∈ weak
    · have hy := covered hx hs eq
      rw [← hw] at hy
      exact at_strong h (hy.resolve_left he)
    have ht := ih u huv hl hu' hx
    have e := SevenOrders.supplies h8 ht hs
    have hs2 : 2 ≤ s := by unfold SevenOrders.Small at hs; omega
    have hes : Even s := by rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have step := StemChain.next_order hs2 hes k eq e
    rw [← hw] at step
    exact SevenOrders.transfer (by omega) ht step

/-- A sufficient condition on thirteen separate embeddings, given the binary embedding. -/
theorem sufficient (h8 : Extension 8 16) (h : Holds requests) : AugmentedInput ∧ QuadrupleInput := by
  have data := finite_targets h8 h
  have ha : AugmentedInput := by
    intro v hv hr
    by_cases hl : v < 34
    · exact FirstRange.seeds (by omega) hr
    by_cases he : v ∈ weak
    · have hx : Extension 10 v :=
        data (10,v) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨v,he,rfl⟩)))
      exact AlternateParents.outer hx
    exact AlternateParents.outer (ThirteenInputs.propagate h8 data v (by omega) hr he).1
  exact ⟨ha,FourDesigns.ordinary_of_augmented ha⟩

end ParticleLoss.ThirteenInputs
