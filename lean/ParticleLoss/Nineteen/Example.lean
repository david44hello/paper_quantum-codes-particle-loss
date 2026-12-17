/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Nineteen.Model
public import ParticleLoss.Kirkman.Statements
public import ParticleLoss.Hanani.Statements
import Mathlib.Tactic

/-! # Checking the positive colors and deriving the code -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Nineteen
open Finset Families Hanani
variable {q K : ℕ}

variable {u : Fin K → Fin q → ℕ} {k : Fin K} {B : Finset (Fin q)}

theorem occupied (h : system u k B) {x : Fin q} (hx : x ∈ B) :
    u k x ≠ 0 ∧ B = Kirkman.cell u k x := by
  obtain ⟨y,hy,rfl⟩ := h
  exact ⟨(mem_filter.mp hx).2.symm ▸ hy,Kirkman.same_cell ⟨y,rfl⟩ hx⟩

theorem certify_proof (u : Fin K → Fin q → ℕ) (r : Fin K) (count : 2*K = q+1)
    (size : ∀ k x, u k x ≠ 0 → (Kirkman.cell u k x).card = 3)
    (pairs : ∀ x y, x ≠ y → ∃! k, u k x ≠ 0 ∧ u k x = u k y)
    (holes : ∀ k, k ≠ r → ∃! x, u k x = 0) : Resolution (system u) r := by
  refine ⟨⟨?_,?_,?_⟩,count,?_⟩
  · rintro k _ ⟨x,hx,rfl⟩
    exact size k x hx
  · intro k B C hb hc x hx hy
    exact (occupied hb hx).2.trans (occupied hc hy).2.symm
  · intro A ha
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp ha
    obtain ⟨k,⟨nz,eq⟩,uniq⟩ := pairs x y ne
    refine ⟨(k,Kirkman.cell u k x),⟨⟨x,nz,rfl⟩,size k x nz,?_⟩,?_⟩
    · simp [insert_subset_iff,Kirkman.cell,eq]
    · rintro ⟨l,C⟩ ⟨hc,_,sub⟩
      have hi : x ∈ C := sub (by simp)
      have hj : y ∈ C := sub (by simp)
      change system u l C at hc
      obtain ⟨nl,he⟩ := occupied hc hi
      rw [he] at hj
      have hl := uniq l ⟨nl,(mem_filter.mp hj).2.symm⟩
      exact Prod.ext hl (he.trans (congrArg (fun a => Kirkman.cell u a x) hl))
  · intro k hk
    have miss (x) : ¬ Through (system u) 3 x k ↔ u k x = 0 := by
      constructor
      · intro h
        by_contra nz
        exact h ⟨_,⟨x,nz,rfl⟩,size k x nz,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
      · rintro hz ⟨B,hb,_,hx⟩
        exact (occupied hb hx).1 hz
    obtain ⟨x,hx,uniq⟩ := holes k hk
    exact ⟨x,(miss x).mpr hx,fun y hy => uniq y ((miss y).mp hy)⟩

set_option maxHeartbeats 2500000 in
theorem checked : Resolution (system data) 9 := by
  apply certify_proof data 9 (by decide)
  · decide +kernel
  · intro x y h
    rw [Fintype.existsUnique_iff_card_one]
    revert x y
    decide +kernel
  · intro k h
    rw [Fintype.existsUnique_iff_card_one]
    revert k
    decide +kernel

theorem nineteen_proof : Resolution (system data) 9 ∧ Links.classSize (system data) 9 3 = 3 ∧
    ∀ k, k ≠ 9 → Links.classSize (system data) k 3 = 6 := by
  obtain ⟨hr,ha⟩ := sizes checked
  refine ⟨checked,by omega,?_⟩
  intro k hk
  have := ha k hk
  omega

theorem code_proof : Attains 3 (cubic (system data)) ∧ Optimal 19 3 10 := by
  have h := (cubic_code (by decide : 1 ≤ 19) checked.sts checked.count).1
  exact ⟨h,optimal_of_attains (by decide) (by decide) h⟩

end ParticleLoss.Nineteen
