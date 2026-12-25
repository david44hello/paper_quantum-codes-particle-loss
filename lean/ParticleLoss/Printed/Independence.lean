/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Printed.Moments
import Mathlib.Tactic

/-! # Triangular independence of the creation and annihilation maps -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Printed
open Finset ParticleLoss.TwoMode ParticleLoss.Symmetric
open scoped ComplexConjugate
variable {M N K n r p j : ℕ}

theorem below_first (n : ℕ) (bs : List Bool) (x : Word) (i : ℕ)
    (hi : i < bs.count true) : build n bs x i = 0 := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases b
    · have lt : i < bs.count true := by simpa using hi
      simp [build,create,createX,ih i lt]
    · cases i with
      | zero => simp [build,create,createY]
      | succ i =>
        have lt : i < bs.count true := by simpa using hi
        simp [build,create,createY,ih i lt]

theorem first_entry (n : ℕ) (bs : List Bool) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x, build n bs x (bs.count true) = c * x 0 := by
  induction bs with
  | nil => exact ⟨1,one_ne_zero,fun x => by simp [build]⟩
  | cons b bs ih =>
    obtain ⟨c,ne,hc⟩ := ih
    cases b
    · have le : bs.count true ≤ bs.length := List.count_le_length
      have nz : (↑(n+bs.length):ℂ)+1-bs.count true ≠ 0 := sub_ne_zero.mpr
        (by exact_mod_cast (show n+bs.length+1 ≠ bs.count true by omega))
      refine ⟨_,mul_ne_zero nz ne,?_⟩
      intro x
      simp [build,create,createX,hc,mul_assoc]
    · have nz : (↑(bs.count true+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (bs.count true)
      refine ⟨_,mul_ne_zero nz ne,?_⟩
      intro x
      simp [build,create,createY,hc,mul_assoc]

theorem pivot (hj : 1 ≤ j) (s : Index j) :
    ∃ i : Fin (4*j+1), ∃ k : Fin (out j+1),
      column j s i k ≠ 0 ∧ ∀ t : Index j, s.1 ≤ t.1 → t ≠ s → column j t i k = 0 := by
  let i : Fin (4*j+1) := ⟨s.2.val,by omega⟩
  let k : Fin (out j+1) := ⟨s.1.val,by unfold out;omega⟩
  have row (t : Index j) (eq : t.1 = s.1) :
      column j t i k = factor j *
        build (3*j) (letters j s.1) (window (delta (4*j) s.2) t.2) ((letters j s.1).count true) := by
    rw [letters_count s]
    unfold column act
    rw [eq]
  obtain ⟨a,ne,ha⟩ := first_entry (3*j) (letters j s.1)
  refine ⟨i,k,?_,?_⟩
  · rw [row s rfl,ha]
    simp only [window,Nat.add_zero,delta,↓reduceIte]
    exact mul_ne_zero (factor_ne hj) (mul_ne_zero ne (inv_ne_zero (weight_ne (by omega))))
  · intro t le diff
    rcases le.eq_or_lt with eq | lt
    · have off : s.2.val ≠ t.2.val := fun e => diff (Prod.ext eq.symm (Fin.ext e.symm))
      rw [row t eq.symm,ha]
      simp only [window,Nat.add_zero,delta,ite_eq_right off,mul_zero]
    · have low : k.val < (letters j t.1).count true := by rw [letters_count t]; exact lt
      unfold column act
      rw [below_first _ _ _ _ low,mul_zero]

theorem maps_independent (hj : 1 ≤ j) : LinearIndependent ℂ (column j) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c rel
  by_contra! bad
  let active := univ.filter (fun t => c t ≠ 0)
  have nonempty : active.Nonempty := by simpa [active,Finset.Nonempty] using bad
  obtain ⟨s,hs,minimal⟩ := exists_min_image active Prod.fst nonempty
  obtain ⟨i,k,nz,other⟩ := pivot hj s
  have coord := congrFun (congrFun rel i) k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at coord
  rw [sum_eq_single s] at coord
  · exact mul_ne_zero (mem_filter.mp hs).2 nz coord
  · intro t _ ts
    by_cases z : c t = 0
    · rw [z,zero_mul]
    rw [other t (minimal t (mem_filter.mpr ⟨mem_univ _,z⟩)) ts,mul_zero]
  · simp

end ParticleLoss.Printed
