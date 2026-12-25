/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Boson.Counting
public import ParticleLoss.Nested.Words
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Boson
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

theorem cut_hit {Z : Occ q r} {T : Occ q m} {B : Occ q n}
    (h : Z.toMultiset + T.toMultiset = B.toMultiset) :
    cut q n m r Z T B * conj (cut q n m r Z T B) =
      (ways B.toMultiset Z.toMultiset : ℂ) * (n.choose m : ℂ)⁻¹ := by
  have hw : ways B.toMultiset T.toMultiset = ways B.toMultiset Z.toMultiset := by
    rw [← h, ways_symm]
  simp only [cut, of_apply, ite_eq_left h, coeff, hw, map_mul, Complex.conj_ofReal,
    Nested.conj_scale]
  rw [mul_mul_mul_comm, Nested.scale_sq, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

theorem cut_miss {Z : Occ q r} {T : Occ q m} {B : Occ q n}
    (h : Z.toMultiset + T.toMultiset ≠ B.toMultiset) :
    cut q n m r Z T B = 0 := by simp [cut,h]

def join (hn : r + m = n) (Z : Occ q r) (T : Occ q m) : Occ q n :=
  Sym.mk (Z.toMultiset + T.toMultiset) (by simp [hn])

theorem join_eq (hn : r + m = n) (Z : Occ q r) (T : Occ q m) :
    (join hn Z T).toMultiset = Z.toMultiset + T.toMultiset := rfl

theorem col_mass (hn : r + m = n) (Z : Occ q r) (B : Occ q n) :
    (∑ T, conj (cut q n m r Z T B) * cut q n m r Z T B) =
      (ways B.toMultiset Z.toMultiset : ℂ) * (n.choose m : ℂ)⁻¹ := by
  by_cases hz : Z.toMultiset ≤ B.toMultiset
  · let T : Occ q m := Sym.mk (B.toMultiset - Z.toMultiset) (by
      rw [Multiset.card_sub hz, Sym.card_coe, Sym.card_coe]; omega)
    have ht : Z.toMultiset + T.toMultiset = B.toMultiset :=
      (add_comm _ _).trans (Multiset.sub_add_cancel hz)
    rw [sum_eq_single T, mul_comm, cut_hit ht]
    · intro S _ hne
      have hmis : Z.toMultiset + S.toMultiset ≠ B.toMultiset :=
        fun he => hne (Sym.ext (add_left_cancel (he.trans ht.symm)))
      rw [cut_miss hmis, mul_zero]
    · simp
  · rw [ways_zero hz, Nat.cast_zero, zero_mul]
    apply sum_eq_zero
    intro T _
    have hmis : Z.toMultiset + T.toMultiset ≠ B.toMultiset := fun he =>
      hz (by rw [← he]; exact Multiset.le_add_right _ _)
    rw [cut_miss hmis, mul_zero]

theorem cut_tp_proof (hn : r + m = n) :
    ∑ Z, (cut q n m r Z)ᴴ * cut q n m r Z = 1 := by
  ext B C
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, ← starRingEnd_apply,
    Matrix.one_apply]
  by_cases h : B = C
  · subst C
    simp only [col_mass hn, ↓reduceIte]
    rw [← Finset.sum_mul, ← Nat.cast_sum, column_count_proof,
      Nat.choose_symm_of_eq_add hn.symm]
    exact mul_inv_cancel₀ (by exact_mod_cast (Nat.choose_pos (by omega : m ≤ n)).ne')
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro Z _
    apply sum_eq_zero
    intro T _
    by_cases he : Z.toMultiset + T.toMultiset = B.toMultiset
    · have hmis : Z.toMultiset + T.toMultiset ≠ C.toMultiset :=
        fun he' => h (Sym.ext (he.symm.trans he'))
      rw [cut_miss hmis, mul_zero]
    · rw [cut_miss he, map_zero, zero_mul]

theorem row_mass (hn : r + m = n) (Z : Occ q r) (T : Occ q m) :
    (∑ B, cut q n m r Z T B * conj (cut q n m r Z T B)) =
      (ways (Z.toMultiset + T.toMultiset) Z.toMultiset : ℂ) * (n.choose m : ℂ)⁻¹ := by
  rw [sum_eq_single (join hn Z T), cut_hit (join_eq hn Z T).symm, join_eq]
  · intro C _ hne
    have hmis : Z.toMultiset + T.toMultiset ≠ C.toMultiset :=
      fun he => hne (Sym.ext he.symm)
    rw [cut_miss hmis, zero_mul]
  · simp

theorem cut_uniform_proof (hq : 1 ≤ q) (hn : r + m = n) :
    ∑ Z, cut q n m r Z * (cut q n m r Z)ᴴ =
      (ratio q n m r : ℂ) • (1 : Matrix (Occ q m) (Occ q m) ℂ) := by
  ext T S
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, ← starRingEnd_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : T = S
  · subst S
    simp only [row_mass hn, ↓reduceIte, mul_one]
    rw [← Finset.sum_mul, ← Nat.cast_sum, row_count_proof hq, show q+m+r = q+n by omega]
    simp [ratio, div_eq_mul_inv]
  · rw [ite_eq_right h, mul_zero]
    apply sum_eq_zero
    intro Z _
    apply sum_eq_zero
    intro B _
    by_cases he : Z.toMultiset + T.toMultiset = B.toMultiset
    · have hmis : Z.toMultiset + S.toMultiset ≠ B.toMultiset :=
        fun he' => h (Sym.ext (add_left_cancel (he.trans he'.symm)))
      rw [cut_miss hmis, map_zero, mul_zero]
    · rw [cut_miss he, zero_mul]

end ParticleLoss.Boson
