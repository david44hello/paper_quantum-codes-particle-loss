/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Entropy.Model
import Mathlib.Tactic

/-! # Eigenvalue counts and trace normalization -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Entropy
open Finset Matrix ParticleLoss.Bound ParticleLoss.Spectral
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} {K : ℕ}
variable [Fintype A] [Fintype E]
variable {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}

theorem sum_formula [DecidableEq A] (M : Matrix A A ℂ) (h : M.IsHermitian) :
    entropy M = ∑ i, Real.negMulLog (h.eigenvalues i) := by
  rw [entropy, dif_pos h]

theorem shift_rank [DecidableEq A] (M : Matrix A A ℂ) (h : M.IsHermitian) (r : ℝ) :
    (M - (r : ℂ) • 1).rank = (univ.filter fun i => h.eigenvalues i ≠ r).card := by
  classical
  let U := h.eigenvectorUnitary
  have he : M - (r : ℂ) • 1 =
      (U : Matrix A A ℂ) * diagonal (fun i => (h.eigenvalues i : ℂ) - (r : ℂ)) *
        (↑(star U) : Matrix A A ℂ) := by
    have hm : M = (U : Matrix A A ℂ) * diagonal (fun i => (h.eigenvalues i : ℂ)) *
        (↑(star U) : Matrix A A ℂ) := h.spectral_theorem
    have hd : diagonal (fun _ : A => (r : ℂ)) = (r : ℂ) • (1 : Matrix A A ℂ) := by
      ext i j
      by_cases e : i = j <;> simp [e, Matrix.one_apply]
    rw [← diagonal_sub, hd, Matrix.mul_sub, Matrix.sub_mul, ← hm, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, Unitary.coe_mul_star_self]
  rw [he]
  simp [-isUnit_iff_ne_zero, -Unitary.coe_star, rank_diagonal, Fintype.card_subtype, sub_eq_zero]

/-- Geometric multiplicity agrees with the spectral sum convention. -/
theorem count [DecidableEq A] (M : Matrix A A ℂ) (h : M.IsHermitian) (r : ℝ) :
    mult M r = (univ.filter fun i => h.eigenvalues i = r).card := by
  have hs := rank_shift M (r : ℂ)
  rw [shift_rank M h] at hs
  have hp := card_filter_add_card_filter_not (s := univ) (fun i => h.eigenvalues i = r)
  rw [card_univ] at hp
  exact Nat.add_left_cancel (hs.trans ((Nat.add_comm _ _).trans hp).symm)

/-- The eigenvalues of a density matrix form a probability distribution. -/
theorem probabilities [DecidableEq A] (M : Matrix A A ℂ) (h : Density M) :
    (∀ i, 0 ≤ h.1.1.eigenvalues i) ∧ ∑ i, h.1.1.eigenvalues i = 1 := by
  refine ⟨h.1.eigenvalues_nonneg, Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  exact h.1.1.trace_eq_sum_eigenvalues.symm.trans h.2

end ParticleLoss.Entropy
