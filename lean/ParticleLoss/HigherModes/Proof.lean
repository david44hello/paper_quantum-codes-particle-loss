/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HigherModes.Model
public import ParticleLoss.Schur.Statements
import Mathlib.Tactic

/-! # Opposite phases distinguish the dual from the original symmetric power -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HigherModes
open Finset Matrix ParticleLoss.Boson ParticleLoss.Power ParticleLoss.SectorAction
variable {q n : ℕ} {M : Matrix (Occ q n) (Occ q n) ℂ}

open ParticleLoss.Schur

private theorem det_turn (i : Fin q) (z : ℂ) : (turn i z).det = z := by
  simp [turn, Matrix.det_diagonal]

private theorem invariant (h : Intertwines M) (U : Modes q)
    (hu : Uᴴ * U = 1) (hd : U.det = 1) :
    sym U n * M * (sym U n)ᵀ = M := by
  have hs := (symmetric_laws hu n U).1
  have hi : (sym U n)ᵀ * (sym U n).map star = 1 := by
    rw [← Matrix.conjTranspose_transpose, ← transpose_mul, hs, transpose_one]
  rw [h U hu hd, Matrix.mul_assoc, mul_eq_one_comm.mp hi, Matrix.mul_one]

/-- A phase and its inverse on two modes have determinant one. -/
private theorem character (h : Intertwines M) (A B : Occ q n) (hne : M A B ≠ 0)
    (i j : Fin q) (z : ℂ) (hz : ‖z‖ = 1) :
    z ^ (A.toMultiset.count i + B.toMultiset.count i) =
      z ^ (A.toMultiset.count j + B.toMultiset.count j) := by
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hj := turn_unitary j (z := z⁻¹) (by rw [norm_inv, hz, inv_one])
  have hu : (turn i z * turn j z⁻¹)ᴴ * (turn i z * turn j z⁻¹) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (turn i z)ᴴ,
      turn_unitary i hz, Matrix.one_mul, hj]
  have hd : (turn i z * turn j z⁻¹).det = 1 := by
    rw [Matrix.det_mul, det_turn, det_turn, mul_inv_cancel₀ nz]
  have e := invariant h _ hu hd
  rw [(symmetric_laws hj n _).2, sym_turn, sym_turn, diagonal_mul_diagonal,
    diagonal_transpose] at e
  have entry := congrArg (fun T => T A B) e
  simp only [mul_diagonal, diagonal_mul, inv_pow] at entry
  apply (div_eq_one_iff_eq (pow_ne_zero _ nz)).mp
  apply mul_right_cancel₀ hne
  rw [one_mul, pow_add, pow_add, div_eq_mul_inv, mul_inv]
  convert entry using 1
  ring

theorem weights_proof (h : Intertwines M) (A B : Occ q n) (hne : M A B ≠ 0) (i j : Fin q) :
    A.toMultiset.count i + B.toMultiset.count i =
      A.toMultiset.count j + B.toMultiset.count j := by
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z (n+n+1) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero (n+n))⟩
  have lt (k : Fin q) : A.toMultiset.count k + B.toMultiset.count k < n+n+1 :=
    Nat.lt_succ_of_le (Nat.add_le_add
      ((Multiset.count_le_card _ _).trans_eq A.property)
      ((Multiset.count_le_card _ _).trans_eq B.property))
  exact hz.pow_inj (lt i) (lt j)
    (character h A B hne i j z (hz.norm'_eq_one (Nat.succ_ne_zero _)))

theorem pure_column_proof (hq : 3 ≤ q) (hn : 1 ≤ n) (h : Intertwines M)
    (A B : Occ q n) (i : Fin q) (hi : B.toMultiset.count i = n) : M A B = 0 := by
  by_contra nz
  have total (C : Occ q n) : ∑ k, C.toMultiset.count k = n := by
    rw [Multiset.sum_count_eq_card (fun _ _ => mem_univ _), Sym.card_coe]
  have bound : (∑ _ : Fin q, n) ≤ ∑ k, (A.toMultiset.count k + B.toMultiset.count k) := by
    apply sum_le_sum
    intro k _
    rw [weights_proof h A B nz k i, hi]
    exact Nat.le_add_left _ _
  rw [sum_add_distrib, total, total, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at bound
  have := Nat.mul_le_mul_right n hq
  omega

theorem no_unitary_proof (hq : 3 ≤ q) (hn : 1 ≤ n) :
    ¬ ∃ M : Matrix (Occ q n) (Occ q n) ℂ, Mᴴ * M = 1 ∧ Intertwines M := by
  rintro ⟨M, hu, h⟩
  let i : Fin q := ⟨0, by omega⟩
  let B : Occ q n := Sym.mk (Multiset.replicate n i) (Multiset.card_replicate _ _)
  have hi : B.toMultiset.count i = n := Multiset.count_replicate_self _ _
  have diag := congrArg (fun T => T B B) hu
  simp only [Matrix.mul_apply, pure_column_proof hq hn h _ B i hi, mul_zero,
    Finset.sum_const_zero, Matrix.one_apply_eq] at diag
  exact zero_ne_one diag

end ParticleLoss.HigherModes
