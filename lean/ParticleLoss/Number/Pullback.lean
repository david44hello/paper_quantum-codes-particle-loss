/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Number.Model
import Mathlib.Tactic

/-! # The mode observable and its column range -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Number
open Finset Matrix ParticleLoss.Bound ParticleLoss.Spectral
open scoped ComplexConjugate ComplexOrder
variable {A E I J : Type} {K n : ℕ}
variable [Fintype A] [Fintype E] [Fintype J]
variable {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}
variable {R : J → Matrix E A ℂ} {d : ℝ}

/-- The mode number operator is positive. -/
theorem positive (n : ℕ) (R : J → Matrix E A ℂ) (v : E → ℂ) :
    (number n R v).PosSemidef := by
  have hn : 0 ≤ (n : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.zero_le_real]
    exact Nat.cast_nonneg n
  exact (posSemidef_self_mul_conjTranspose _).smul hn

omit [Fintype J] in
theorem diagonal_entry (X : Matrix A J ℂ) (B : Matrix A A ℂ) (j : J) :
    (Xᴴ * B * X) j j = star (X.col j) ⬝ᵥ (B *ᵥ X.col j) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  rfl

/-- One-particle pullback identity for any survivor matrix. -/
theorem pairing (n : ℕ) (R : J → Matrix E A ℂ) (v : E → ℂ) (B : Matrix A A ℂ) :
    trace (B * number n R v) =
      (n : ℂ) * (star v ⬝ᵥ ((∑ j, R j * B * (R j)ᴴ) *ᵥ v)) := by
  rw [number, Matrix.mul_smul, trace_smul, smul_eq_mul, ← Matrix.mul_assoc,
    trace_mul_cycle, Matrix.trace, Matrix.sum_mulVec, dotProduct_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [diag_apply, diagonal_entry]
  change star ((R j)ᴴ *ᵥ v) ⬝ᵥ (B *ᵥ (R j)ᴴ *ᵥ v) = _
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
    mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

theorem scalar_range (M : Matrix A A ℂ) (c : ℂ) (hc : c ≠ 0) :
    LinearMap.range (c • M).mulVecLin = LinearMap.range M.mulVecLin := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨c • u, by rw [mulVecLin_apply,mulVecLin_apply,smul_mulVec,Matrix.mulVec_smul]⟩
  · rintro ⟨u,rfl⟩
    exact ⟨c⁻¹ • u, by
      rw [mulVecLin_apply,mulVecLin_apply,smul_mulVec,Matrix.mulVec_smul,smul_inv_smul₀ hc]⟩

theorem gram_range (X : Matrix A J ℂ) :
    LinearMap.range (X * Xᴴ).mulVecLin = LinearMap.range X.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · exact rank_self_mul_conjTranspose X

/-- Exact range as the span of creations over all residual occupations. -/
theorem range_number (hn : 0 < n) (R : J → Matrix E A ℂ) (v : E → ℂ) :
    LinearMap.range (number n R v).mulVecLin =
      Submodule.span ℂ (Set.range fun j => (R j)ᴴ *ᵥ v) := by
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [number, scalar_range _ _ hc, gram_range, range_mulVecLin]
  rfl

end ParticleLoss.Number
