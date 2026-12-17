/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.AlternateParents.Model
public import ParticleLoss.TenInTwentyTwo.Statements
import Mathlib.Tactic

/-! # Restoring the three embeddings with alternative predecessors -/
@[expose] public section
noncomputable section

namespace ParticleLoss.AlternateParents
open ParticleLoss.Subsystem ParticleLoss.FourDesigns ParticleLoss.Families
open ParticleLoss.FiniteStart ParticleLoss.SevenOrders

theorem four_in_ten : Extension 4 10 := by
  let e := Fin.castLEEmb (show 4 ≤ 10 by decide)
  let f := Fin.castLEEmb (show 4 ≤ 21 by decide)
  have cells : ∀ i x, (Ten.cell StemChain.corner i x).map e =
      Ten.cell Seventy.color (f i) (e x) := by
    unfold e f
    decide +kernel
  refine ⟨_,_,_,_,StemChain.four_subsystem.1,Seventy.table.1,e,f,?_⟩
  rintro i _ ⟨x,rfl⟩
  exact ⟨e x,cells i x⟩

theorem first26 : Extension 10 26 ∧ Extension 4 26 := by
  have a : Extension 10 26 := StemChain.next_order (by decide) (by decide) 0 rfl base2
  exact ⟨a,Replacement.transitive (by decide) four_in_ten a⟩

theorem rise (h : Inputs) : Extension 58 146 ∧ Extension 26 146 ∧ Extension 10 146 := by
  have e58 : Extension 26 58 := StemChain.next_order (by decide) (by decide) 0 rfl first26.1
  have e146 : Extension 58 146 :=
    StemChain.next_order (by decide) (by decide) 2 rfl h.2.2.2.2.1
  have e := Replacement.transitive (by decide) e58 e146
  exact ⟨e146,e,Replacement.transitive (by decide) first26.1 e⟩

theorem outer {s v : ℕ} (h : Extension s v) : Aug v := by
  obtain ⟨_,k,_,D,_,hd,_⟩ := h
  exact ⟨k,D,hd⟩

/-- At the three exceptions the weaker conclusion suffices. -/
theorem exceptions (h : Inputs) (v : ℕ) (he : ExceptionAt v) : Aug v := by
  have e418 : Extension 146 418 :=
    StemChain.next_order (by decide) (by decide) 10 rfl (rise h).2.2
  rcases he with rfl|rfl|rfl
  · exact outer h.2.2.2.2.1
  · exact outer (rise h).1
  · exact outer e418

theorem starting (h : Inputs) : Three 34 ∧ Three 38 ∧ Three 46 ∧ Three 50 ∧ Three 62 ∧
    Three 70 ∧ Extension 34 70 := by
  obtain ⟨⟨ha,hb⟩,h38,h46,h50,_,h62,h70⟩ := h
  have h34 : Three 34 :=
    ⟨ha,StemChain.next_order (by decide) (by decide) 0 rfl base4,hb⟩
  exact ⟨h34,h38,h46,⟨TenInTwentyTwo.larger.1,h50⟩,⟨TenInTwentyTwo.larger.2,h62⟩,
    transfer (by decide) h34 h70,h70⟩

theorem from_seventy (h : Inputs) : Three 158 ∧ Three 406 ∧ Three 1250 := by
  obtain ⟨_,_,_,_,_,h70,e70⟩ := starting h
  have a : Extension 26 70 := StemChain.next_order (by decide) (by decide) 1 rfl first26.2
  have b : Extension 70 158 := StemChain.next_order (by decide) (by decide) 1 rfl a
  have c : Extension 34 158 := Replacement.transitive (by decide) e70 b
  have d : Extension 158 406 := StemChain.next_order (by decide) (by decide) 7 rfl c
  have h158 := transfer (by decide) h70 b
  have e : Extension 70 182 := StemChain.next_order (by decide) (by decide) 3 rfl h70.2.1
  have h182 := transfer (by decide) h70 e
  have f : Extension 4 182 := Replacement.transitive (by decide) base4 h182.2.1
  have g : Extension 182 538 := StemChain.next_order (by decide) (by decide) 14 rfl f
  have i : Extension 538 1250 := StemChain.next_order (by decide) (by decide) 14 rfl g
  exact ⟨h158,transfer (by decide) h158 d,transfer (by decide) (transfer (by decide) h182 g) i⟩

theorem from_fifty (h : Inputs) : Three 1226 := by
  have h50 := (starting h).2.2.2.1
  have a : Extension 22 50 :=
    StemChain.next_order (by decide) (by decide) 0 rfl EightInTwentyTwo.extension
  have b : Extension 50 106 := StemChain.next_order (by decide) (by decide) 0 rfl a
  have c : Extension 106 218 := StemChain.next_order (by decide) (by decide) 0 rfl b
  have d : Extension 218 442 := StemChain.next_order (by decide) (by decide) 0 rfl c
  have e : Extension 50 442 := Replacement.transitive (by decide)
    (Replacement.transitive (by decide) b c) d
  have f : Extension 442 1226 := StemChain.next_order (by decide) (by decide) 28 rfl e
  exact transfer (by decide) (transfer (by decide) h50 e) f

/-- The embedding of twenty-six in 430 uses another outer resolution
than the route carrying the three independent witnesses. -/
theorem from_thirty_eight (h : Inputs) : Three 170 ∧ Three 430 ∧ Three 1238 := by
  have h38 := h.2.1
  have a : Extension 38 82 := StemChain.next_order (by decide) (by decide) 0 rfl h38.2.2
  have b : Extension 82 170 := StemChain.next_order (by decide) (by decide) 0 rfl a
  have c : Extension 38 94 := StemChain.next_order (by decide) (by decide) 1 rfl h38.1
  have d : Extension 94 206 := StemChain.next_order (by decide) (by decide) 1 rfl c
  have e : Extension 206 430 := StemChain.next_order (by decide) (by decide) 1 rfl d
  have h206 := transfer (by decide) (transfer (by decide) h38 c) d
  have h430 := transfer (by decide) h206 e
  have f : Extension 4 146 := Replacement.transitive (by decide) four_in_ten (rise h).2.2
  have g : Extension 146 430 := StemChain.next_order (by decide) (by decide) 11 rfl f
  have i : Extension 26 430 := Replacement.transitive (by decide) (rise h).2.1 g
  have j : Extension 430 1238 := StemChain.next_order (by decide) (by decide) 31 rfl i
  exact ⟨transfer (by decide) (transfer (by decide) h38 a) b,h430,transfer (by decide) h430 j⟩

/-- All seven successors have independent constructions from the small orders. -/
theorem alternatives (h8 : Extension 8 16) (h : Inputs) (v : ℕ) (ha : Alternative v) :
    Three v := by
  -- The path through 442 does not need the binary embedding used by the general step.
  clear h8
  obtain ⟨a,b,c⟩ := from_seventy h
  obtain ⟨d,e,f⟩ := from_thirty_eight h
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact d
  · exact b
  · exact e
  · exact from_fifty h
  · exact f
  · exact c

theorem base (h : Inputs) (v : ℕ) (hv : 34 ≤ v) (hu : v < 74) (hr : Needed v)
    (he : ¬ ExceptionAt v) : Three v := by
  obtain ⟨h34,h38,h46,h50,h62,h70,_⟩ := starting h
  unfold Needed at hr
  unfold ExceptionAt at he
  have cases : v = 34 ∨ v = 38 ∨ v = 46 ∨ v = 50 ∨ v = 62 ∨ v = 70 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h34
  · exact h38
  · exact h46
  · exact h50
  · exact h62
  · exact h70

theorem children {v s k w : ℕ} (he : ExceptionAt v) (hs : SevenOrders.Small s)
    (eq : v = 2*s+12*k+6) (hw : w = 3*v-2*s) (hn : ¬ ExceptionAt w) : Alternative w := by
  unfold ExceptionAt at hn
  unfold Alternative
  rcases he with rfl|rfl|rfl <;> rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- Retain all three embeddings outside the exceptional set. -/
theorem propagate (h8 : Extension 8 16) (h : Inputs) (v : ℕ) (hv : 34 ≤ v)
    (hr : Needed v) (he : ¬ ExceptionAt v) : Three v := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases hu : v < 74
    · exact base h v hv hu hr he
    obtain ⟨u,s,k,hl,huv,hu',hs,eq,hw⟩ := SevenOrders.predecessor (by omega) hr
    by_cases hx : ExceptionAt u
    · exact alternatives h8 h v (children hx hs eq hw he)
    have ht := ih u huv hl hu' hx
    have e := SevenOrders.supplies h8 ht hs
    have hs2 : 2 ≤ s := by unfold SevenOrders.Small at hs; omega
    have hes : Even s := by rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have step := StemChain.next_order hs2 hes k eq e
    rw [← hw] at step
    exact transfer (by omega) ht step

/-- The fourteen extensions and the binary embedding suffice for both inputs. -/
theorem sufficient (h8 : Extension 8 16) (h : Inputs) : AugmentedInput ∧ QuadrupleInput := by
  have ha : AugmentedInput := by
    intro v hv hr
    by_cases hl : v < 34
    · exact FirstRange.seeds (by omega) hr
    by_cases he : ExceptionAt v
    · exact exceptions h v he
    exact outer (AlternateParents.propagate h8 h v (by omega) hr he).1
  exact ⟨ha,FourDesigns.ordinary_of_augmented ha⟩

end ParticleLoss.AlternateParents
