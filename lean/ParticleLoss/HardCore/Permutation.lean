/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HardCore.Phases
import Mathlib.Tactic

/-! # Transitivity and the diagonal mean -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HardCore
open Finset Matrix ParticleLoss.Bound ParticleLoss.Nested ParticleLoss.Entropy
open ParticleLoss.Input ParticleLoss.Covariance
open scoped ComplexOrder ComplexConjugate
variable {q n N t K : ℕ}

/-- Mode permutations are transitive on fixed-cardinality occupations. -/
theorem transitive (Y Z : Sector q n) : ∃ σ, rename σ Y = Z := by
  let f : {i : Fin q // i ∈ Y.val} ≃ {i : Fin q // i ∈ Z.val} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,Y.property,Z.property])
  refine ⟨f.extendSubtype, Subtype.ext (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact f.extendSubtype_mem i hi
  · rw [Z.property,(rename f.extendSubtype Y).property]

theorem mean_sum {L D : Type} [Fintype L] [Fintype D] (f : L → D → ℂ) :
    ∑ j, mean (fun i => f i j) = mean (fun i => ∑ j, f i j) := by
  unfold mean
  rw [← Finset.mul_sum, sum_comm]

/-- The permutation mean of each diagonal entry is the normalized trace. -/
theorem diagonal_mean (M : Matrix (Sector q n) (Sector q n) ℂ) (Y : Sector q n) :
    mean (fun σ => M (rename σ Y) (rename σ Y)) =
      (Fintype.card (Sector q n) : ℂ)⁻¹ * trace M := by
  have hi (Z : Sector q n) : mean (fun σ => M (rename σ Z) (rename σ Z)) =
      mean (fun σ => M (rename σ Y) (rename σ Y)) := by
    obtain ⟨τ,rfl⟩ := transitive Y Z
    simp only [← rename_mul, mean]
    exact congrArg ((Fintype.card (Equiv.Perm (Fin q)) : ℂ)⁻¹ * ·)
      (Equiv.sum_comp (Equiv.mulRight τ) (fun σ => M (rename σ Y) (rename σ Y)))
  have ht (σ : Equiv.Perm (Fin q)) :
      (∑ Z, M (rename σ Z) (rename σ Z)) = trace M :=
    Equiv.sum_comp (renameEquiv σ n) (fun Z => M Z Z)
  have hs := mean_sum (fun σ Z => M (rename σ Z) (rename σ Z))
  simp only [hi, sum_const, card_univ, nsmul_eq_mul, ht, mean_constant] at hs
  have hcard : (Fintype.card (Sector q n) : ℂ) ≠ 0 :=
    by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨Y⟩).ne'
  rw [← hs, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

theorem mean_prod {L D : Type} [Fintype L] [Fintype D] (f : L × D → ℂ) :
    mean f = mean (fun i => mean (fun j => f (i,j))) := by
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_inv,
    ← Finset.mul_sum, mul_assoc]

theorem average_entry (M : Matrix (Sector q n) (Sector q n) ℂ) (Y Z : Sector q n) :
    average M Y Z = mean (fun σ =>
      if Y = Z then M (rename σ Y) (rename σ Y) else 0) := by
  have he : average M Y Z =
      mean (fun g : Choice q => act (action n g) M Y Z) := by
    simp only [average, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mean, Finset.mul_sum]
  rw [he,mean_prod]
  congr 1
  funext σ
  have h := dephase M (rename σ Y) (rename σ Z)
  have hi : rename σ Y = rename σ Z ↔ Y = Z := (renameEquiv σ n).injective.eq_iff
  simpa only [changed_entry,rename_one,action,hi] using h

/-- The joint sign and permutation average is exactly uniform. -/
theorem uniform_average (M : Matrix (Sector q n) (Sector q n) ℂ) (hm : Density M) :
    average M = uniform (Sector q n) := by
  ext Y Z
  rw [average_entry, uniform, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : Y = Z
  · simp only [ite_eq_left h, diagonal_mean, hm.2]
  · simp only [ite_eq_right h, mean_constant, mul_zero]

end ParticleLoss.HardCore
