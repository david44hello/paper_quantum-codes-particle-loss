/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.AllButOne.Blocks
import Mathlib.Tactic

/-! # Keeping index eight out of the induction -/
@[expose] public section
noncomputable section

namespace ParticleLoss.AllButOne
open Finset GroupDesign Hanani HananiGlue KirkmanOrders Families
open SixGroups (Label entry)
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] {n q : ℕ}
theorem locate_proof (hn : 16 ≤ n) (skip : n ∉ HananiOrders.small)
    (h27 : n ≠ 27) (h37 : n ≠ 37) (h38 : n ≠ 38) (h60 : n ≠ 60) (h66 : n ≠ 66) :
    ∃ q t, Usable q ∧ 3 ≤ q ∧ q ≠ 8 ∧ (t = 0 ∨ 3 ≤ t) ∧ t ≠ 8 ∧
      t ≤ q ∧ q < n ∧ n = 4*q+t := by
  obtain ⟨m,t,hm,hm3,ht3,ht,hlt,eq⟩ := HananiOrders.locate hn skip h27 h66
  by_cases e : m = 8
  · by_cases h : n ≤ 35
    · exact ⟨7,n-28,by unfold Usable; decide,by decide,by decide,by omega,
        by omega,by omega,by omega,by omega⟩
    · exact ⟨9,n-36,by unfold Usable; decide,by decide,by decide,by omega,
        by omega,by omega,by omega,by omega⟩
  by_cases f : t = 8
  · subst t
    by_cases h : m = 9
    · exact ⟨11,0,by unfold Usable; decide,by decide,by decide,.inl rfl,by decide,
        by decide,by omega,by omega⟩
    by_cases k : m = 16
    · exact ⟨17,4,by unfold Usable; decide,by decide,by decide,.inr (by decide),
        by decide,by decide,by omega,by omega⟩
    unfold Usable at hm
    by_cases r : m % 6 = 5
    · exact ⟨m+2,0,by unfold Usable; omega,by omega,by omega,.inl rfl,by decide,
        by omega,by omega,by omega⟩
    have big : 19 ≤ m := by omega
    exact ⟨m-2,16,by unfold Usable; omega,by omega,by omega,.inr (by decide),by decide,
      by omega,by omega,by omega⟩
  exact ⟨m,t,hm,hm3,e,ht3,f,ht,hlt,eq⟩

theorem small (hs : n ∈ HananiOrders.small) (h8 : n ≠ 8) : H n := by
  have h4 := HananiTables.systems 4 (by decide)
  have h6 := HananiTables.systems 6 (by decide)
  obtain ⟨h5,h9⟩ := HananiSeeds.systems
  simp only [HananiOrders.small,mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h4
  · exact h5
  · exact h6
  · exact FortyThree.system
  · exact (h8 rfl).elim
  · exact h9
  · exact HananiTables.systems 10 (by decide)
  · exact HananiTables.systems 11 (by decide)
  · exact HananiTables.systems 13 (by decide)
  · exact EightyFive.systems 14 (by decide)
  · exact HananiTables.systems 17 (by decide)
  · exact OneOhNine.systems 18 (by decide)
  · exact HananiTrim.twenty_one h4 h5
  · exact OneThirtyThree.system
  · exact SixGroups.systems.1
  · exact HananiTables.systems 29 (by decide)
  · exact HananiTrim.thirty h6
  · exact SixGroups.systems.2

/-- The induction for larger orders never uses index eight. -/
theorem systems_proof (hn : 3 ≤ n) (h8 : n ≠ 8) : H n := by
  obtain ⟨h0,h3,h12,h15,h27⟩ := HananiOrders.basic
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases skip : n ∈ HananiOrders.small
    · exact small skip h8
    by_cases large : 16 ≤ n
    · by_cases e27 : n = 27
      · exact e27.symm ▸ h27
      by_cases e37 : n = 37
      · exact e37.symm ▸ exceptions_proof.1
      by_cases e38 : n = 38
      · exact e38.symm ▸ exceptions_proof.2.1
      by_cases e60 : n = 60
      · exact e60.symm ▸ exceptions_proof.2.2
      by_cases e66 : n = 66
      · subst n
        exact HananiOrders.sixty_six (HananiTables.systems 6 (by decide))
      obtain ⟨m,t,hm,hm3,hm8,ht3,ht8,ht,hlt,eq⟩ :=
        locate_proof large skip e27 e37 e38 e60 e66
      rw [eq]
      apply HananiOrders.interval hm t ht (ih m hlt hm3 hm8)
      rcases ht3 with rfl | ht3
      · exact h0
      · exact ih t (lt_of_le_of_lt ht hlt) ht3 ht8
    simp [HananiOrders.small] at skip
    have hx : n = 3 ∨ n = 12 ∨ n = 15 := by omega
    rcases hx with rfl | rfl | rfl
    · exact h3
    · exact h12
    · exact h15

theorem realized_proof (hq : 3 ≤ q) (hr : q % 6 = 1) (h7 : q ≠ 7) (h13 : q ≠ 13)
    (h49 : q ≠ 49) : HananiCodes.Realized q := by
  apply HananiCodes.realize
  have eq : q = 6*(q/6)+1 := by omega
  rw [eq]
  exact systems_proof (by omega) (by omega)

theorem both_branches_proof (hq : 3 ≤ q) (hr : q % 6 = 1 ∨ q % 6 = 3)
    (h7 : q ≠ 7) (h13 : q ≠ 13) (h49 : q ≠ 49) :
    ∃ D : Blocks q ((q+1)/2), Uniform D 3 2 ∧ Attains 3 (cubic D) ∧
      Optimal q 3 ((q+1)/2) := by
  apply TripleCodes.witness hq hr
  intro h
  obtain ⟨D,r,hd,_⟩ := realized_proof hq h h7 h13 h49
  exact ⟨_,D,hd.sts,hd.count⟩

end ParticleLoss.AllButOne
