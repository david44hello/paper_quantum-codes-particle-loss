/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Majorana.Lower
public import ParticleLoss.RecoveryCriterion.Statements
import Mathlib.Tactic

/-! # From the Majorana Gram law to the normalized physical loss channel -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Majorana
open Finset Nested
open scoped ComplexConjugate

theorem dot_smul (a : ℂ) (u v : State) : dot (a • u) v = a * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem dot_smul' (a : ℂ) (u v : State) : dot u (a • v) = conj a * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem dot_add (u v w : State) : dot (u+v) w = dot u w + dot v w := by
  simp [dot,add_mul,sum_add_distrib]

theorem dot_add' (u v w : State) : dot u (v+w) = dot u v + dot u w := by
  simp [dot,mul_add,sum_add_distrib]

theorem lower_gram (i j : Mode) (k l : Fin 8) :
    dot (lower i (basis k)) (lower j (basis l)) =
      if k = l ∧ i = j then (2:ℂ)⁻¹ else 0 := by
  rw [annihilation_proof, annihilation_proof]
  simp only [dot_smul,dot_smul',dot_add,dot_add']
  unfold dot
  rw [error_gram_proof,error_gram_proof,error_gram_proof,error_gram_proof]
  have two : conj (2 : ℂ) = 2 := by rw [show (2 : ℂ) = 1 + 1 by norm_num,map_add,map_one]
  by_cases he : k = l <;> by_cases hi : i = j <;>
    norm_num [he,hi,Complex.I_mul_I,two]
  ring_nf
  norm_num [two]

theorem from_four (k : Fin 7) : embed (four k) = basis k.succ := by
  funext B
  rw [embed]
  split
  · rfl
  · rename_i h
    exact (off_four k B h).symm

theorem supported (i : Mode) (k : Fin 7) (B : Occupation) (h : B.card ≠ 3) :
    lower i (basis k.succ) B = 0 := by
  rw [lower]
  split
  · rfl
  · rename_i hi
    rw [off_four k _ (by rw [card_insert_of_notMem hi]; omega),mul_zero]

/-- Restricting the annihilation images to three particles loses no terms. -/
theorem physical_gram (i j : Mode) (k l : Fin 7) :
    marginal (splitLoss 8 4 1 true (four k)) (splitLoss 8 4 1 true (four l))
      (singleMode i) (singleMode j) =
      if k = l ∧ i = j then (8:ℂ)⁻¹ else 0 := by
  have eq : (∑ Y : Sector 8 3, lower i (basis k.succ) Y.val *
      conj (lower j (basis l.succ) Y.val)) = dot (lower i (basis k.succ)) (lower j (basis l.succ)) := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro B nh
    have no : B.card ≠ 3 := fun he => nh ⟨⟨B,he⟩,rfl⟩
    rw [supported i k B no,zero_mul]
  have scale_out (Y : Sector 8 3) :
      splitLoss 8 4 1 true (four k) Y (singleMode i) *
        conj (splitLoss 8 4 1 true (four l) Y (singleMode j)) =
      (scale 4 * scale 4) *
        (lower i (basis k.succ) Y.val * conj (lower j (basis l.succ) Y.val)) := by
    rw [one_loss_proof,one_loss_proof,from_four,from_four,map_neg,map_mul,conj_scale]
    ring
  simp only [marginal, scale_out, ← Finset.mul_sum, eq, lower_gram, scale_sq, Fin.succ_inj]
  split <;> norm_num

theorem via_errors_proof : Orth four ∧ Corrects (Nested.splitLoss 8 4 1 true) four ∧
    ∃ D : Design 8 4 1 7, Affine.Linked Affine.planes D ∧ four = word D (fun _ => 1) := by
  obtain ⟨ho,_,hw⟩ := plane_words_proof
  refine ⟨ho,?_,hw⟩
  apply RecoveryCriterion.common_corrects (G := fun i j => if i = j then (8:ℂ)⁻¹ else 0)
    (by decide) (SquareFree.normalized_split (by decide) true) ho
  intro k l x y
  obtain ⟨i,hi⟩ := card_eq_one.mp x.property
  obtain ⟨j,hj⟩ := card_eq_one.mp y.property
  rw [show x = singleMode i from Subtype.ext hi,show y = singleMode j from Subtype.ext hj,
    physical_gram]
  by_cases h : k = l <;> simp [h,singleMode]

end ParticleLoss.Majorana
