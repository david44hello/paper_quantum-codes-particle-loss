/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Spectral.Model
import Mathlib.Tactic

/-! # Eigenspaces of rectangular products -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Spectral
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate ComplexOrder
variable {A E I : Type} {K : ℕ}
variable [Fintype A] [Fintype E]
variable {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}

open Module.End

theorem eigen_iff {M : Matrix E E ℂ} {v : E → ℂ} {z : ℂ} :
    v ∈ eigenspace M.mulVecLin z ↔ M *ᵥ v = z • v :=
  mem_eigenspace_iff

/-- For a nonzero eigenvalue the second factor is injective on the eigenspace. -/
theorem product_le (X : Matrix A E ℂ) (Y : Matrix E A ℂ) (z : ℂ) (hz : z ≠ 0) :
    mult (X * Y) z ≤ mult (Y * X) z := by
  have h (v : A → ℂ) (hv : v ∈ eigenspace (X * Y).mulVecLin z) :
      Y.mulVecLin v ∈ eigenspace (Y * X).mulVecLin z := by
    rw [eigen_iff, mulVecLin_apply, ← mulVec_mulVec, mulVec_mulVec v X Y, eigen_iff.mp hv,
      Matrix.mulVec_smul]
  let f := Y.mulVecLin.restrict h
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro u v e
  have e' : Y *ᵥ u.val = Y *ᵥ v.val := congrArg Subtype.val e
  have ee := congrArg (X *ᵥ ·) e'
  rw [mulVec_mulVec, mulVec_mulVec, eigen_iff.mp u.property, eigen_iff.mp v.property] at ee
  exact Subtype.ext (smul_right_injective _ hz ee)

/-- Nonzero eigenvalues of either Gram matrix have equal multiplicities. -/
theorem swap_mult (X : Matrix A E ℂ) (z : ℂ) (hz : z ≠ 0) :
    mult (X * Xᴴ) z = mult (Xᴴ * X) z := by
  exact le_antisymm (product_le X Xᴴ z hz) (product_le Xᴴ X z hz)

theorem rank_shift [DecidableEq E] (M : Matrix E E ℂ) (z : ℂ) :
    (M - z • 1).rank + mult M z = Fintype.card E := by
  have h : LinearMap.ker (M - z • 1).mulVecLin = eigenspace M.mulVecLin z := by
    ext v
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec,
      sub_eq_zero, eigen_iff]
  rw [mult, ← h, Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]

theorem transpose_mult (M : Matrix E E ℂ) (z : ℂ) :
    mult Mᵀ z = mult M z := by
  classical
  have h := rank_shift Mᵀ z
  rw [← transpose_one (n := E) (α := ℂ), ← transpose_smul, ← transpose_sub, rank_transpose] at h
  exact Nat.add_left_cancel (h.trans (rank_shift M z).symm)

end ParticleLoss.Spectral
