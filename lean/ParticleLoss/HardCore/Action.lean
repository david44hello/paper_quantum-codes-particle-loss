/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HardCore.Model
public import ParticleLoss.Covariance.Statements
import Mathlib.Tactic

/-! # Relabeling occupations and intertwining the split -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HardCore
open Finset Matrix ParticleLoss.Bound ParticleLoss.Nested ParticleLoss.Entropy
open ParticleLoss.Input ParticleLoss.Covariance
open scoped ComplexOrder ComplexConjugate
variable {q n N t K : ℕ}

theorem rename_one (Y : Sector q n) : rename 1 Y = Y := by
  apply Subtype.ext
  ext i
  simp [rename]
  rfl

theorem rename_mul (σ τ : Equiv.Perm (Fin q)) (Y : Sector q n) :
    rename (σ * τ) Y = rename σ (rename τ Y) := by
  apply Subtype.ext
  simp only [rename, Finset.map_map]
  rfl

def renameEquiv (σ : Equiv.Perm (Fin q)) (n : ℕ) : Equiv.Perm (Sector q n) where
  toFun := rename σ
  invFun := rename σ⁻¹
  left_inv x := by rw [← rename_mul, inv_mul_cancel,rename_one]
  right_inv x := by rw [← rename_mul, mul_inv_cancel,rename_one]

theorem phase_unit (z : Fin q → ℂ) (hz : ∀ i, z i * conj (z i) = 1) (Y : Sector q n) :
    phase z Y * conj (phase z Y) = 1 := by
  simp only [phase, map_prod, ← prod_mul_distrib, hz, prod_const_one]

/-- Every unit diagonal phase and permutation acts unitarily on occupations. -/
theorem unitary (z : Fin q → ℂ) (hz : ∀ i, z i * conj (z i) = 1)
    (σ : Equiv.Perm (Fin q)) (n : ℕ) :
    (changeModes z σ n)ᴴ * changeModes z σ n = 1 := by
  ext Y Z
  rw [Matrix.mul_apply, ← Equiv.sum_comp (renameEquiv σ n).symm]
  have hr (B : Sector q n) : rename σ ((renameEquiv σ n).symm B) = B :=
    (renameEquiv σ n).apply_symm_apply B
  simp only [conjTranspose_apply, changeModes, of_apply, hr, ← starRingEnd_apply]
  rw [sum_eq_single Y]
  · by_cases he : Y = Z
    · subst Z
      simpa only [ite_true, Matrix.one_apply_eq, mul_comm (conj _)] using phase_unit z hz Y
    · simp [he, Ne.symm he]
  · intro B _ hB
    simp [Ne.symm hB]
  · simp

theorem vector (z : Fin q → ℂ) (σ : Equiv.Perm (Fin q)) (x : Sector q n → ℂ)
    (Y : Sector q n) :
    (changeModes z σ n *ᵥ x) Y = phase z (rename σ Y) * x (rename σ Y) := by
  simp [mulVec, dotProduct, changeModes, ite_mul]

theorem both {m : ℕ} (z : Fin q → ℂ) (σ : Equiv.Perm (Fin q))
    (X : Matrix (Sector q m) (Sector q n) ℂ) (Y : Sector q m) (Z : Sector q n) :
    (changeModes z σ m * X * (changeModes z σ n)ᵀ) Y Z =
      phase z (rename σ Y) * X (rename σ Y) (rename σ Z) * phase z (rename σ Z) := by
  simp [Matrix.mul_apply, changeModes, ite_mul, mul_ite]

/-- The hard-core split intertwines these actions at every loss count. -/
theorem respects (ht : t ≤ N) (z : Fin q → ℂ) (hz : ∀ i, z i * conj (z i) = 1)
    (σ : Equiv.Perm (Fin q)) :
    Respects (splitLoss q N t false) (changeModes z σ N)
      (changeModes z σ (N-t)) (changeModes z σ t) := by
  refine ⟨HardCore.unitary z hz σ N, HardCore.unitary z hz σ _,
    HardCore.unitary z hz σ _, ?_⟩
  intro x
  ext Y Z
  rw [both,of_apply,of_apply]
  have he : (rename σ Y).val ∪ (rename σ Z).val = (Y.val ∪ Z.val).map σ.toEmbedding :=
    (map_union Y.val Z.val).symm
  have hc := congrArg Finset.card he
  rw [card_map] at hc
  unfold splitLoss
  by_cases h : (Y.val ∪ Z.val).card = N
  · have hr := hc.trans h
    rw [dite_eq_left h, dite_eq_left hr, vector]
    let B : Sector q N := ⟨Y.val ∪ Z.val,h⟩
    have e : (⟨(rename σ Y).val ∪ (rename σ Z).val,hr⟩ : Sector q N) = rename σ B :=
      Subtype.ext he
    rw [e]
    have hd := (SquareFree.join_disjoint (Nat.sub_add_cancel ht) (rename σ Y) (rename σ Z)).mp hr
    have hp : phase z (rename σ B) = phase z (rename σ Y) * phase z (rename σ Z) := by
      rw [← e]
      exact prod_union hd
    change phase z (rename σ B) * x (rename σ B) * _ * _ = _
    rw [hp]
    simp only [sign, Bool.false_eq_true, ite_false, mul_one]
    ring
  · simp only [dite_eq_right h, dite_eq_right (show _ ≠ N from fun e => h (hc.symm.trans e)),
      mul_zero, zero_mul]

end ParticleLoss.HardCore
