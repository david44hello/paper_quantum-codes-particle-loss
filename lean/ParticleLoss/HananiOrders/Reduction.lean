/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiOrders.Interval
import Mathlib.Tactic

/-! # Covering the remaining positive indices -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HananiOrders
open Finset Hanani HananiGlue GroupDesign KirkmanOrders
variable {n q t : ℕ}
theorem locate_proof (hn : 16 ≤ n) (skip : n ∉ small) (h27 : n ≠ 27) (h66 : n ≠ 66) :
    ∃ q t, Usable q ∧ 3 ≤ q ∧ (t = 0 ∨ 3 ≤ t) ∧ t ≤ q ∧ q < n ∧ n = 4*q+t := by
  suffices h : ∃ q, Usable q ∧ 3 ≤ q ∧ (n = 4*q ∨ 4*q+3 ≤ n) ∧ n ≤ 5*q by
    obtain ⟨q,hq,h3,lo,hi⟩ := h
    exact ⟨q,n-4*q,hq,h3,by omega,by omega,by omega,by omega⟩
  by_cases hn' : 87 ≤ n
  · obtain ⟨q,hq,lo,hi⟩ := KirkmanOrders.large (m := (n-3)/4) (by omega)
    exact ⟨q,.inr (.inr (.inr (.inr hq))),by omega,.inr (by omega),by omega⟩
  simp [small] at skip
  by_cases h20 : n ≤ 20
  · exact ⟨4,.inl rfl,by decide,by omega,by omega⟩
  by_cases h25 : n ≤ 25
  · exact ⟨5,by unfold Usable; decide,by decide,by omega,by omega⟩
  by_cases h35 : n ≤ 35
  · exact ⟨7,by unfold Usable; decide,by decide,by omega,by omega⟩
  by_cases h40 : n ≤ 40
  · exact ⟨8,by unfold Usable; decide,by decide,by omega,by omega⟩
  by_cases h45 : n ≤ 45
  · exact ⟨9,by unfold Usable; decide,by decide,by omega,by omega⟩
  by_cases h55 : n ≤ 55
  · exact ⟨11,by unfold Usable; decide,by decide,by omega,by omega⟩
  by_cases h65 : n ≤ 65
  · exact ⟨13,by unfold Usable; decide,by decide,by omega,by omega⟩
  by_cases h80 : n ≤ 80
  · exact ⟨16,by unfold Usable; decide,by decide,by omega,by omega⟩
  exact ⟨19,by unfold Usable; decide,by decide,by omega,by omega⟩

theorem induction_proof (cases : ∀ i ∈ small, H i) (hn : 3 ≤ n) : H n := by
  obtain ⟨h0,h3,h12,h15,h27⟩ := basic_proof
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases skip : n ∈ small
    · exact cases n skip
    by_cases large : 16 ≤ n
    · by_cases eq27 : n = 27
      · exact eq27.symm ▸ h27
      by_cases eq66 : n = 66
      · subst n
        exact sixty_six_proof (cases 6 (by decide))
      obtain ⟨q,t,hq,hq3,ht3,ht,hlt,eq⟩ := locate_proof large skip eq27 eq66
      rw [eq]
      apply interval_proof hq t ht (ih q hlt hq3)
      rcases ht3 with rfl | ht3
      · exact h0
      · exact ih t (lt_of_le_of_lt ht hlt) ht3
    simp [small] at skip
    have hx : n = 3 ∨ n = 12 ∨ n = 15 := by omega
    rcases hx with rfl | rfl | rfl
    · exact h3
    · exact h12
    · exact h15

theorem reduction_proof : ExistenceInput ↔ ∀ i ∈ small, H i := by
  constructor
  · intro h i hi
    have hb : 3 ≤ i := by simp [small] at hi; omega
    exact h (6*i+1) (by omega) (by omega) (by omega) (by omega)
  · intro h v hv hm h7 h13
    have eq : v = 6*(v/6)+1 := by omega
    rw [eq]
    exact induction_proof h (by omega)

end ParticleLoss.HananiOrders
