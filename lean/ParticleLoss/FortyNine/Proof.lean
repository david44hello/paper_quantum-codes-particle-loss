/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.FortyNine.Model
public import ParticleLoss.AllButOne.Statements
import Mathlib.Tactic

/-! # Incidence on 49 modes and the full three-particle range -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FortyNine
open Finset Families Hanani
variable {q : ℕ}
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem sizes_proof : ∀ k x, data k x ≠ 0 → (Kirkman.cell data k x).card = 3 := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem pairs_proof : ∀ x y, x ≠ y → ∃! k, data k x ≠ 0 ∧ data k x = data k y := by
  intro x y hne
  rw [Fintype.existsUnique_iff_card_one]
  revert x y
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem omitted_proof : ∀ k, (univ.filter fun x => data k x = 0).card =
    if k.val < 21 then 1 else 7 := by
  decide +kernel

theorem partition_proof : Uniform (Nineteen.system data) 3 2 := by
  refine ⟨?_,?_,?_⟩
  · rintro k _ ⟨x,hx,rfl⟩
    exact sizes_proof k x hx
  · intro k B C hb hc x hx hy
    exact (Nineteen.occupied hb hx).2.trans (Nineteen.occupied hc hy).2.symm
  · intro A ha
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp ha
    obtain ⟨k,⟨nz,eq⟩,uniq⟩ := pairs_proof x y ne
    refine ⟨(k,Kirkman.cell data k x),⟨⟨x,nz,rfl⟩,sizes_proof k x nz,?_⟩,?_⟩
    · simp [insert_subset_iff,Kirkman.cell,eq]
    · rintro ⟨l,C⟩ ⟨hc,_,sub⟩
      have hi : x ∈ C := sub (by simp)
      have hj : y ∈ C := sub (by simp)
      change Nineteen.system data l C at hc
      obtain ⟨nl,he⟩ := Nineteen.occupied hc hi
      rw [he] at hj
      have hl := uniq l ⟨nl,(mem_filter.mp hj).2.symm⟩
      exact Prod.ext hl (he.trans (congrArg (fun a => Kirkman.cell data a x) hl))

theorem code_proof : Attains 3 (cubic (Nineteen.system data)) ∧ Optimal 49 3 25 := by
  have hw := (cubic_code (by decide : 1 ≤ 49) partition_proof (by decide)).1
  exact ⟨hw,optimal_of_attains (by decide) (by decide) hw⟩

/-- The disjoint class partition required for the unrestricted code. -/
theorem partitions_proof : HananiInput := by
  intro v hv hr h7 h13
  by_cases h : v = 49
  · subst v
    exact ⟨25,_,partition_proof,rfl⟩
  obtain ⟨D,r,hd,_⟩ := AllButOne.realized hv hr h7 h13 h
  exact ⟨_,D,hd.sts,hd.count⟩

/-- Theorem 6(i), including a decoder on the full stated range. -/
theorem three_particles_proof (hq : 3 ≤ q) (hr : q % 6 = 1 ∨ q % 6 = 3)
    (h7 : q ≠ 7) (h13 : q ≠ 13) :
    ∃ D : Blocks q ((q+1)/2), Uniform D 3 2 ∧ Attains 3 (cubic D) ∧
      Optimal q 3 ((q+1)/2) := by
  apply TripleCodes.witness hq hr
  exact fun he => partitions_proof q hq he h7 h13

end ParticleLoss.FortyNine
