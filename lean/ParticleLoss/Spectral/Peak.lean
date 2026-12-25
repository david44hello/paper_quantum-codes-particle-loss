/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Spectral.Swap
import Mathlib.Tactic

/-! # The largest eigenvalue of a density matrix -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Spectral
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate ComplexOrder
variable {A E I : Type} {K : ℕ}
variable [Fintype A] [Fintype E]
variable {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}

open Module.End

theorem mult_le (M : Matrix E E ℂ) (z : ℂ) : mult M z ≤ Fintype.card E := by
  classical
  rw [← rank_shift M z]
  exact Nat.le_add_left _ _

theorem positive_mult {M : Matrix E E ℂ} {v : E → ℂ} {z : ℂ}
    (hv : v ≠ 0) (he : M *ᵥ v = z • v) : 0 < mult M z :=
  Module.finrank_pos_iff.mpr
    ⟨⟨⟨v, eigen_iff.mpr he⟩, 0, fun eq => hv (congrArg Subtype.val eq)⟩⟩

theorem bound_of_diagonal [DecidableEq E] {M : Matrix E E ℂ} (hs : M.IsHermitian)
    (r : ℝ) (h : ∀ i, hs.eigenvalues i ≤ r) :
    ((r : ℂ) • 1 - M).PosSemidef := by
  let U : Matrix E E ℂ := hs.eigenvectorUnitary
  let D := diagonal (RCLike.ofReal ∘ hs.eigenvalues : E → ℂ)
  have hu : U * Uᴴ = 1 := hs.eigenvectorUnitary.2.2
  have hD : M = U * D * Uᴴ := hs.spectral_theorem
  have hdiag : ((r : ℂ) • (1 : Matrix E E ℂ) - D).PosSemidef := by
    unfold D
    rw [← diagonal_one', ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Function.comp_apply, sub_nonneg]
    exact Complex.real_le_real.mpr (h i)
  have hconj := hdiag.mul_mul_conjTranspose_same U
  rwa [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul,
    hu, ← hD] at hconj

/-- Every complex density matrix has a largest eigenvalue of positive multiplicity. -/
theorem highest_exists [DecidableEq E] (M : Matrix E E ℂ) (hs : M.PosSemidef)
    (ht : trace M = 1) :
    ∃ r : ℝ, Highest M r ∧ mult M r ≤ Fintype.card E := by
  have hn : M ≠ 0 := by
    intro eq
    rw [eq, trace_zero] at ht
    exact zero_ne_one ht
  have hz : hs.1.eigenvalues ≠ 0 := mt hs.1.eigenvalues_eq_zero_iff.mp hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  have hp := lt_of_le_of_ne (hs.eigenvalues_nonneg j) (Ne.symm hj)
  obtain ⟨i,_,hi⟩ := exists_max_image univ hs.1.eigenvalues ⟨j,mem_univ j⟩
  refine ⟨hs.1.eigenvalues i, ⟨lt_of_lt_of_le hp (hi j (mem_univ j)), ?_,
    bound_of_diagonal hs.1 _ (fun x => hi x (mem_univ x))⟩, mult_le _ _⟩
  have hne := (WithLp.ofLp_eq_zero 2).ne.2 (hs.1.eigenvectorBasis.orthonormal.ne_zero i)
  apply positive_mult hne
  rw [hs.1.mulVec_eigenvectorBasis]
  ext e
  simp [Complex.real_smul]

end ParticleLoss.Spectral
