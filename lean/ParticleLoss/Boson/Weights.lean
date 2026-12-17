/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Boson.Model
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Boson
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

theorem sector_card_proof (q n : ℕ) : Fintype.card (Occ q n) = (q+n-1).choose n := by
  simpa only [Fintype.card_fin] using Sym.card_sym_eq_choose (α := Fin q) n

theorem count_sum (B : Occ q n) : ∑ i, B.toMultiset.count i = n := by
  rw [Multiset.sum_count_eq_card (fun _ _ => mem_univ _), Sym.card_coe]

/-- Mark one particle in a multiset of size r+1 and erase it.
The remaining multiplicity in its mode determines the number of markings. -/
theorem marked_sum (F : Occ q (r+1) → ℕ) :
    (∑ Z, F Z) * (r+1) =
      ∑ U : Occ q r, ∑ i, F (i ::ₛ U) * (U.toMultiset.count i + 1) := by
  have h (i : Fin q) :
      (∑ U : Occ q r, F (i ::ₛ U) * (U.toMultiset.count i + 1)) =
        ∑ Z, F Z * Z.toMultiset.count i := by
    apply Fintype.sum_of_injective (Sym.cons i) (fun _ _ he => (Sym.cons_inj_right _ _ _).mp he)
    · intro Z hz
      have hnot : i ∉ Z.toMultiset := fun hi => hz ⟨Z.erase i hi, Sym.cons_erase hi⟩
      rw [Multiset.count_eq_zero_of_notMem hnot, mul_zero]
    · intro U
      rw [Sym.coe_cons, Multiset.count_cons_self]
  conv_rhs => rw [Finset.sum_comm]
  simp_rw [h]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, count_sum, Finset.sum_mul]

theorem ways_symm (Z T : Multiset (Fin q)) : ways (Z + T) Z = ways (Z + T) T := by
  apply prod_congr rfl
  intro i _
  exact Nat.choose_symm_of_eq_add (Multiset.count_add i Z T)

theorem ways_zero {B Z : Multiset (Fin q)} (h : ¬ Z ≤ B) : ways B Z = 0 := by
  rw [Multiset.le_iff_count] at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact Finset.prod_eq_zero (mem_univ i) (Nat.choose_eq_zero_of_lt hi)

theorem ways_out (B Z : Multiset (Fin q)) (i : Fin q) :
    ways B (i ::ₘ Z) * (Z.count i + 1) + ways B Z * Z.count i =
      ways B Z * B.count i := by
  let f := fun j => (B.count j).choose (Z.count j)
  let g := fun j => (B.count j).choose ((i ::ₘ Z).count j)
  have he : ∏ j ∈ univ.erase i, g j = ∏ j ∈ univ.erase i, f j := by
    apply prod_congr rfl
    intro j hj
    simp [g,f,Multiset.count_cons_of_ne (mem_erase.mp hj).1]
  change (∏ j, g j) * _ + (∏ j, f j) * _ = (∏ j, f j) * _
  rw [← prod_erase_mul _ g (mem_univ i), ← prod_erase_mul _ f (mem_univ i), he,
    mul_assoc, mul_assoc _ (f i), mul_assoc _ (f i), ← mul_add]
  congr 1
  simp only [g, f, Multiset.count_cons_self, Nat.choose_succ_right_eq]
  by_cases h : Z.count i ≤ B.count i
  · rw [← mul_add, Nat.sub_add_cancel h]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
    simp

theorem ways_in (T Z : Multiset (Fin q)) (i : Fin q) :
    ways ((i ::ₘ Z) + T) (i ::ₘ Z) * (Z.count i + 1) =
      ways (Z + T) Z * (Z.count i + T.count i + 1) := by
  let f := fun j => ((Z + T).count j).choose (Z.count j)
  let g := fun j => (((i ::ₘ Z) + T).count j).choose ((i ::ₘ Z).count j)
  have he : ∏ j ∈ univ.erase i, g j = ∏ j ∈ univ.erase i, f j := by
    apply prod_congr rfl
    intro j hj
    simp only [g,f,Multiset.count_add,Multiset.count_cons_of_ne (mem_erase.mp hj).1]
  change (∏ j, g j) * _ = (∏ j, f j) * _
  rw [← prod_erase_mul _ g (mem_univ i), ← prod_erase_mul _ f (mem_univ i),
    he, mul_assoc, mul_assoc _ (f i)]
  congr 1
  simp only [g, f, Multiset.count_add, Multiset.count_cons_self]
  rw [Nat.add_right_comm (Z.count i) 1, ← Nat.add_one_mul_choose_eq, mul_comm]

end ParticleLoss.Boson
