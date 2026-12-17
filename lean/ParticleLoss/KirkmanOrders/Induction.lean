/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.KirkmanOrders.Initial
import Mathlib.Tactic

/-! # Every admissible order and all three code optima -/

@[expose] public section
noncomputable section

namespace ParticleLoss.KirkmanOrders
open Finset Families Kirkman GroupDesign
variable {n q p r : ℕ}

theorem large {m : ℕ} (hm : 20 ≤ m) :
    ∃ q, (q % 6 = 1 ∨ q % 6 = 5) ∧ m-3 ≤ q ∧ q ≤ m := by
  have cases : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨
      m % 6 = 4 ∨ m % 6 = 5 := by omega
  rcases cases with h | h | h | h | h | h
  · exact ⟨m-1, .inr (by omega),by omega,by omega⟩
  · exact ⟨m, .inl h,by omega,le_rfl⟩
  · exact ⟨m-1, .inl (by omega),by omega,by omega⟩
  · exact ⟨m-2, .inl (by omega),by omega,by omega⟩
  · exact ⟨m-3, .inl (by omega),le_rfl,by omega⟩
  · exact ⟨m, .inr h,by omega,le_rfl⟩

theorem locate_proof (hn : 16 ≤ n) (h26 : n ≠ 26) (h27 : n ≠ 27) :
    ∃ q t, Usable q ∧ t ≤ q ∧ q < n ∧ n = 4*q+t := by
  suffices h : ∃ q, Usable q ∧ 4*q ≤ n ∧ n ≤ 5*q by
    obtain ⟨q,hq,lo,hi⟩ := h
    exact ⟨q,n-4*q,hq,by omega,by omega,by omega⟩
  by_cases hn' : 80 ≤ n
  · obtain ⟨q,hq,lo,hi⟩ := large (m := n/4) (by omega)
    exact ⟨q,.inr (.inr (.inr (.inr hq))),by omega,by omega⟩
  by_cases h₁ : n ≤ 20
  · exact ⟨4,.inl rfl,by omega,by omega⟩
  by_cases h₂ : n ≤ 25
  · exact ⟨5,by unfold Usable; decide,by omega,by omega⟩
  by_cases h₃ : n ≤ 35
  · exact ⟨7,by unfold Usable; decide,by omega,by omega⟩
  by_cases h₄ : n ≤ 40
  · exact ⟨8,by unfold Usable; decide,by omega,by omega⟩
  by_cases h₅ : n ≤ 45
  · exact ⟨9,by unfold Usable; decide,by omega,by omega⟩
  by_cases h₆ : n ≤ 55
  · exact ⟨11,by unfold Usable; decide,by omega,by omega⟩
  by_cases h₇ : n ≤ 65
  · exact ⟨13,by unfold Usable; decide,by omega,by omega⟩
  exact ⟨16,by unfold Usable; decide,by omega,by omega⟩

theorem every_proof (n : ℕ) : K n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 16 ∨ n = 26 ∨ n = 27
    · exact initial_proof h
    obtain ⟨q,t,hq,ht,lt,eq⟩ := locate_proof (n := n) (by omega) (by omega) (by omega)
    rw [eq]
    exact window_proof hq t ht (ih q lt) (ih t (lt_of_le_of_lt ht lt))

theorem kirkman_proof : KirkmanInput := by
  intro q _ hq
  have eq : q = 6*(q/6)+3 := by omega
  change ExistsAt q
  rw [eq]
  exact every_proof _

theorem codes_proof {q : ℕ} (hq : 3 ≤ q) (hs : q % 6 = 3) :
    ∃ D : Blocks q ((q-1)/2), Uniform D 3 2 ∧ Full D ∧ Affine.Realized 3 D ∧
      Attains 3 (cubic (extend D)) ∧ Optimal q 3 ((q+1)/2) := by
  obtain ⟨k,D,d,fd⟩ := kirkman_proof q hq hs
  obtain ⟨eq,rest⟩ := all_codes hq d fd
  subst k
  exact ⟨D,d,fd,rest⟩

end ParticleLoss.KirkmanOrders
