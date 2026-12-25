/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Majorana.Model
public import ParticleLoss.Nested.Words
import Mathlib.Tactic

/-! # Binary supports and the complement stabilizer -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Majorana
open Finset Nested
open scoped ComplexConjugate

def side (k : Fin 8) (b : Bool) : Occupation := if b then (seed k)ᶜ else seed k

theorem sides_unique : ∀ (k l : Fin 8) (b d : Bool), side k b = side l d → k = l ∧ b = d := by
  decide +kernel

theorem side_size : ∀ (k : Fin 7) (b : Bool), (side k.succ b).card = 4 := by
  decide +kernel

theorem side_checks (k : Fin 8) (b : Bool) : checks (side k b) := by
  revert k b
  unfold checks
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem checks_complete (B : Occupation) (h : checks B) : ∃ k b, B = side k b := by
  revert B
  unfold checks
  decide +kernel

theorem side_not (k : Fin 8) (b : Bool) : side k (!b) = (side k b)ᶜ := by
  cases b <;> simp [side]

theorem phase (B : Occupation) (h : checks B) :
    (-1 : ℂ) ^ (B.filter fun i => i.val % 2 = 1).card = 1 := by
  have he : (B.filter fun i => i.val % 2 = 1).card % 2 = 0 := by simpa using h.2 0
  exact (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero he)).neg_one_pow

theorem at_side (k l : Fin 8) (b : Bool) :
    basis k (side l b) = if k = l then scale 2 else 0 := by
  by_cases eq : k = l
  · subst k
    cases b <;> simp [basis,side]
  · have h0 : side l b ≠ seed k := fun h => eq (sides_unique l k b false h).1.symm
    have h1 : side l b ≠ (seed k)ᶜ := fun h => eq (sides_unique l k b true h).1.symm
    simp [basis,h0,h1,eq]

theorem at_other (B : Occupation) (h : ¬ checks B) (k : Fin 8) : basis k B = 0 := by
  have h0 : B ≠ seed k := by rintro rfl; exact h (side_checks k false)
  have h1 : B ≠ (seed k)ᶜ := by rintro rfl; exact h (side_checks k true)
  simp [basis,h0,h1]

theorem encoded_side (x : Fin 8 → ℂ) (k : Fin 8) (b : Bool) :
    encode basis x (side k b) = x k * scale 2 := by
  simp [encode,at_side]

theorem encoded_support (x : Fin 8 → ℂ) (B : Occupation) (hne : encode basis x B ≠ 0) :
    checks B := by
  by_contra no
  exact hne (by simp [encode,at_other B no])

theorem encoded_stable (x : Fin 8 → ℂ) : Stabilized (encode basis x) := by
  refine ⟨encoded_support x,?_⟩
  funext B
  by_cases h : checks B
  · obtain ⟨k,b,rfl⟩ := checks_complete B h
    rw [productXY,phase _ h,← side_not,encoded_side,encoded_side,one_mul]
  · have h' : ¬ checks Bᶜ := by
      intro hc
      obtain ⟨k,b,eq⟩ := checks_complete Bᶜ hc
      apply h
      rw [← compl_compl B,eq,← side_not]
      exact side_checks _ _
    simp [productXY,encode,at_other B h,at_other _ h']

theorem full_space_proof (v : State) : Stabilized v ↔ ∃ x, v = encode basis x := by
  constructor
  · rintro ⟨diag,flip⟩
    have nz : scale 2 ≠ 0 := by simp [scale]
    refine ⟨fun k => v (seed k) / scale 2,?_⟩
    funext B
    by_cases h : checks B
    · obtain ⟨k,b,rfl⟩ := checks_complete B h
      rw [encoded_side,div_mul_cancel₀ _ nz]
      cases b with
      | false => rfl
      | true =>
        have he := congrFun flip (seed k)
        rw [productXY,phase (seed k) (side_checks k false),one_mul] at he
        exact he
    · exact (not_not.mp (mt (diag B) h)).trans (by simp [encode,at_other B h])
  · rintro ⟨x,rfl⟩
    exact encoded_stable x

end ParticleLoss.Majorana
