/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HardCore.Action
import Mathlib.Tactic

/-! # Dephasing by independent signs -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HardCore
open Finset Matrix ParticleLoss.Bound ParticleLoss.Nested ParticleLoss.Entropy
open ParticleLoss.Input ParticleLoss.Covariance
open scoped ComplexOrder ComplexConjugate
variable {q n N t K : ℕ}

theorem sign_unit (b : Bits q) (i : Fin q) : signs b i * conj (signs b i) = 1 := by
  simp [signs]; split <;> simp

theorem changed_entry (z : Fin q → ℂ) (σ : Equiv.Perm (Fin q)) (M : Matrix (Sector q n) (Sector q n) ℂ)
    (Y Z : Sector q n) :
    act (changeModes z σ n) M Y Z =
      phase z (rename σ Y) * M (rename σ Y) (rename σ Z) * conj (phase z (rename σ Z)) := by
  simp [act, Matrix.mul_apply, changeModes, ite_mul, mul_ite, apply_ite (starRingEnd ℂ)]

def flipBit (i : Fin q) (b : Bits q) : Bits q := fun j => if j = i then !(b j) else b j

theorem flip_twice (i : Fin q) (b : Bits q) : flipBit i (flipBit i b) = b := by
  funext j
  by_cases h : j = i <;> simp [flipBit,h]

theorem phase_miss (i : Fin q) (b : Bits q) (S : Finset (Fin q)) (h : i ∉ S) :
    (∏ j ∈ S, signs (flipBit i b) j) = ∏ j ∈ S, signs b j := by
  refine prod_congr rfl fun j hj => ?_
  have hn : j ≠ i := fun e => h (e ▸ hj)
  simp [signs, flipBit, hn]

theorem phase_hit (i : Fin q) (b : Bits q) (Y : Sector q n) (hy : i ∈ Y.val) :
    phase (signs (flipBit i b)) Y = -phase (signs b) Y := by
  have h : signs (flipBit i b) i = -signs b i := by
    cases he : b i <;> simp [signs,flipBit,he]
  rw [phase,phase, ← prod_erase_mul _ _ hy, ← prod_erase_mul Y.val (signs b) hy, h,
    phase_miss _ _ _ (notMem_erase _ _), mul_neg]

theorem mean_constant {L : Type} [Fintype L] [Nonempty L] (c : ℂ) : mean (fun _ : L => c) = c := by
  rw [mean,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀,one_mul]
  exact_mod_cast Fintype.card_ne_zero

/-- Independent uniform sign phases remove precisely the off-diagonal entries. -/
theorem dephase (M : Matrix (Sector q n) (Sector q n) ℂ) (Y Z : Sector q n) :
    mean (fun b : Bits q => act (changeModes (signs b) 1 n) M Y Z) =
      if Y = Z then M Y Y else 0 := by
  simp only [changed_entry,rename_one]
  by_cases e : Y = Z
  · subst Z
    rw [ite_eq_left rfl]
    have h (b : Bits q) : phase (signs b) Y * M Y Y * conj (phase (signs b) Y) = M Y Y := by
      rw [mul_right_comm, phase_unit _ (sign_unit b),one_mul]
    simp_rw [h]
    exact mean_constant _
  rw [ite_eq_right e]
  have hn : ¬Y.val ⊆ Z.val := fun h => e (Subtype.ext
    (eq_of_subset_of_card_le h (Z.property.trans Y.property.symm).le))
  obtain ⟨i,hy,hz⟩ := not_subset.mp hn
  unfold mean
  rw [sum_involution (fun b _ => flipBit i b),mul_zero]
  · intro b _
    have hm : phase (signs (flipBit i b)) Z = phase (signs b) Z := phase_miss i b Z.val hz
    rw [phase_hit i b Y hy,hm,neg_mul,neg_mul,add_neg_cancel]
  · intro b _ _ he
    have h := congrFun he i
    cases hc : b i <;> simp [flipBit, hc] at h
  · intros; exact mem_univ _
  · intro b _
    exact flip_twice i b

end ParticleLoss.HardCore
