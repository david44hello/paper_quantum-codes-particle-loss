/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SquareFree.Counting
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.SquareFree
open Finset Matrix Nested ParticleLoss.Bound
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

theorem cut_hit {Z : Sector q r} {T : Sector q m} {B : Sector q n}
    (fermion : Bool) (h : Z.val ∪ T.val = B.val) :
    cut q n m r fermion Z T B * conj (cut q n m r fermion Z T B) = (n.choose m : ℂ)⁻¹ := by
  simp only [cut, of_apply, h, ↓reduceIte, map_mul, conj_scale]
  rw [mul_mul_mul_comm, parity_unit, one_mul, scale_sq]

theorem cut_miss {Z : Sector q r} {T : Sector q m} {B : Sector q n}
    (fermion : Bool) (h : Z.val ∪ T.val ≠ B.val) : cut q n m r fermion Z T B = 0 := by
  simp [cut, h]

theorem col_mass (hn : r + m = n) (fermion : Bool) (Z : Sector q r) (B : Sector q n) :
    (∑ T, conj (cut q n m r fermion Z T B) * cut q n m r fermion Z T B) =
      if Z.val ⊆ B.val then (n.choose m : ℂ)⁻¹ else 0 := by
  by_cases hz : Z.val ⊆ B.val
  · let T : Sector q m := ⟨B.val \ Z.val, by
      rw [card_sdiff_of_subset hz, B.property, Z.property]; omega⟩
    have hit : Z.val ∪ T.val = B.val := (union_comm _ _).trans (sdiff_union_of_subset hz)
    rw [ite_eq_left hz, sum_eq_single T, mul_comm, cut_hit fermion hit]
    · intro S _ hne
      have hmis : Z.val ∪ S.val ≠ B.val :=
        fun he => hne (Subtype.ext (join_right hn he))
      rw [cut_miss fermion hmis, mul_zero]
    · simp
  · rw [ite_eq_right hz]
    apply sum_eq_zero
    intro T _
    have hmis : Z.val ∪ T.val ≠ B.val := fun he => hz (he ▸ subset_union_left)
    rw [cut_miss fermion hmis, mul_zero]

theorem cut_tp_proof (hn : r + m = n) (fermion : Bool) :
    ∑ Z, (cut q n m r fermion Z)ᴴ * cut q n m r fermion Z = 1 := by
  ext B C
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, ← starRingEnd_apply,
    Matrix.one_apply]
  by_cases h : B = C
  · subst C
    simp only [col_mass hn, ↓reduceIte]
    rw [← sum_filter, sum_const, subset_count, B.property,
      Nat.choose_symm_of_eq_add hn.symm, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (Nat.choose_pos (by omega : m ≤ n)).ne')
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro Z _
    apply sum_eq_zero
    intro T _
    by_cases he : Z.val ∪ T.val = B.val
    · have hmis : Z.val ∪ T.val ≠ C.val := fun he' => h (Subtype.ext (he.symm.trans he'))
      rw [cut_miss fermion hmis, mul_zero]
    · rw [cut_miss fermion he, map_zero, zero_mul]

theorem row_mass (hn : r + m = n) (fermion : Bool) (Z : Sector q r) (T : Sector q m) :
    (∑ B, cut q n m r fermion Z T B * conj (cut q n m r fermion Z T B)) =
      if Z.val ⊆ univ \ T.val then (n.choose m : ℂ)⁻¹ else 0 := by
  by_cases hc : (Z.val ∪ T.val).card = n
  · let B : Sector q n := ⟨Z.val ∪ T.val,hc⟩
    have hit : Z.val ∪ T.val = B.val := rfl
    rw [ite_eq_left ((join_opposite hn Z T).mp hc), sum_eq_single B, cut_hit fermion hit]
    · intro C _ hne
      have hmis : Z.val ∪ T.val ≠ C.val := fun he => hne (Subtype.ext he.symm)
      rw [cut_miss fermion hmis, zero_mul]
    · simp
  · rw [ite_eq_right (mt (join_opposite hn Z T).mpr hc)]
    apply sum_eq_zero
    intro B _
    have hmis : Z.val ∪ T.val ≠ B.val := fun he => hc ((congrArg Finset.card he).trans B.property)
    rw [cut_miss fermion hmis, zero_mul]

theorem cut_uniform_proof (hn : r + m = n) (fermion : Bool) :
    ∑ Z, cut q n m r fermion Z * (cut q n m r fermion Z)ᴴ =
      (ratio q n m r : ℂ) • (1 : Matrix (Sector q m) (Sector q m) ℂ) := by
  ext T S
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, ← starRingEnd_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : T = S
  · subst S
    simp only [row_mass hn, ↓reduceIte]
    rw [mul_one, ← sum_filter, sum_const, subset_count,
      card_sdiff_of_subset (subset_univ T.val), T.property, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp [ratio, div_eq_mul_inv]
  · rw [ite_eq_right h, mul_zero]
    apply sum_eq_zero
    intro Z _
    apply sum_eq_zero
    intro B _
    by_cases he : Z.val ∪ T.val = B.val
    · have hmis : Z.val ∪ S.val ≠ B.val := fun he' => h (Subtype.ext
        ((join_right hn he).trans (join_right hn he').symm))
      rw [cut_miss fermion hmis, map_zero, mul_zero]
    · rw [cut_miss fermion he, zero_mul]

end ParticleLoss.SquareFree
