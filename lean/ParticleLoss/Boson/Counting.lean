/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Boson.Weights
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Boson
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

theorem marked_column (B : Occ q n) (r : ℕ) :
    (∑ Z : Occ q (r+1), ways B.toMultiset Z.toMultiset) * (r+1) +
    (∑ Z : Occ q r, ways B.toMultiset Z.toMultiset) * r =
    (∑ Z : Occ q r, ways B.toMultiset Z.toMultiset) * n := by
  rw [marked_sum, Finset.sum_mul, Finset.sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro U _
  have h := sum_congr (s₁ := (univ : Finset (Fin q))) rfl
    (fun i _ => ways_out B.toMultiset U.toMultiset i)
  simpa only [Sym.coe_cons, sum_add_distrib, ← Finset.mul_sum, count_sum] using h

theorem column_count_proof (B : Occ q n) (r : ℕ) :
    ∑ Z : Occ q r, ways B.toMultiset Z.toMultiset = n.choose r := by
  induction r with
  | zero =>
    rw [Fintype.sum_unique, show (default : Occ q 0) = Sym.nil from Sym.eq_nil_of_card_zero _]
    simp [ways]
  | succ r ih =>
    have h := marked_column B r
    rw [ih] at h
    apply Nat.mul_right_cancel (Nat.succ_pos r)
    rw [Nat.choose_succ_right_eq]
    have hex : n.choose r * (n-r) + n.choose r * r = n.choose r * n := by
      by_cases hr : r ≤ n
      · rw [← mul_add, Nat.sub_add_cancel hr]
      · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hr)]
    exact Nat.add_right_cancel (h.trans hex.symm)

theorem marked_row (T : Occ q m) (r : ℕ) :
    (∑ Z : Occ q (r+1), ways (Z.toMultiset + T.toMultiset) Z.toMultiset) * (r+1) =
    (∑ Z : Occ q r, ways (Z.toMultiset + T.toMultiset) Z.toMultiset) * (r+m+q) := by
  rw [marked_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro U _
  simp only [Sym.coe_cons, ways_in, ← Finset.mul_sum, sum_add_distrib,
    count_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem row_count_proof (hq : 1 ≤ q) (T : Occ q m) (r : ℕ) :
    ∑ Z : Occ q r, ways (Z.toMultiset + T.toMultiset) Z.toMultiset =
      (q+m+r-1).choose r := by
  induction r with
  | zero =>
    rw [Fintype.sum_unique, show (default : Occ q 0) = Sym.nil from Sym.eq_nil_of_card_zero _]
    simp [ways]
  | succ r ih =>
    apply Nat.mul_right_cancel (Nat.succ_pos r)
    rw [marked_row, ih, show q + m + (r+1) - 1 = (q+m+r-1)+1 by omega,
      ← Nat.add_one_mul_choose_eq, show q+m+r-1+1 = r+m+q by omega, mul_comm]

end ParticleLoss.Boson
