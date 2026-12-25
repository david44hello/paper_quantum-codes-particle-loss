/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Transport.Rotate
import Mathlib.Tactic

/-! # Transition weights between the two spectral bases -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Transport
open Finset Matrix ParticleLoss.Bound ParticleLoss.Spectral ParticleLoss.Entropy
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} {K : ℕ}
variable [Fintype A] [Fintype E] [Fintype J] [DecidableEq A] [DecidableEq E]
variable {V : Split I A E} {R : J → Matrix E A ℂ} {d : ℝ}

theorem weight_columns (U : Matrix A A ℂ) (T : Matrix E E ℂ)
    (h : ∑ k, (inBases U T (R k))ᴴ * inBases U T (R k) = 1) (i : A) :
    ∑ j, weights R U T j i = 1 := by
  have hi := congrArg (fun M : Matrix A A ℂ => M i i) h
  apply Complex.ofReal_injective
  unfold weights
  rw [sum_comm]
  simpa only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, ← starRingEnd_apply,
    mul_comm (conj _), Complex.mul_conj, Matrix.one_apply_eq, Complex.ofReal_sum,
    Complex.ofReal_one] using hi

theorem weight_rows (U : Matrix A A ℂ) (T : Matrix E E ℂ)
    (h : ∑ k, inBases U T (R k) * (inBases U T (R k))ᴴ = (d : ℂ) • 1) (j : E) :
    ∑ i, weights R U T j i = d := by
  have hj := congrArg (fun M : Matrix E E ℂ => M j j) h
  apply Complex.ofReal_injective
  unfold weights
  rw [sum_comm]
  simpa only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, ← starRingEnd_apply,
    Complex.mul_conj, Matrix.one_apply_eq, Complex.ofReal_sum, Matrix.smul_apply,
    smul_eq_mul, mul_one] using hj

theorem weight_image (U : Matrix A A ℂ) (T : Matrix E E ℂ) (a : A → ℝ) (b : E → ℝ)
    (h : ∑ k, inBases U T (R k) * diagonal (fun i => (a i : ℂ)) * (inBases U T (R k))ᴴ =
      diagonal (fun j => (b j : ℂ))) (j : E) :
    ∑ i, weights R U T j i * a i = b j := by
  have hj := congrArg (fun M : Matrix E E ℂ => M j j) h
  rw [Matrix.sum_apply, diagonal_apply_eq] at hj
  apply Complex.ofReal_injective
  simp only [weights, Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [sum_comm, ← hj]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, conjTranspose_apply, ← starRingEnd_apply, mul_right_comm, Complex.mul_conj]

/-- In eigenbases the further trace becomes a matrix of nonnegative weights.
The columns sum to one, the rows to the dimension ratio. -/
theorem transition (hf : Further V R d) (M : Matrix A A ℂ) (hm : Density M)
    (hb : Density (send R M)) :
    Moves (weights R hm.1.1.eigenvectorUnitary hb.1.1.eigenvectorUnitary) d
      hm.1.1.eigenvalues hb.1.1.eigenvalues := by
  let U : Matrix A A ℂ := hm.1.1.eigenvectorUnitary
  let T : Matrix E E ℂ := hb.1.1.eigenvectorUnitary
  have hT := hb.1.1.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hT
  exact ⟨fun j i => sum_nonneg fun k _ => Complex.normSq_nonneg _,
    weight_columns U T (rotate_tp hf U T hm.1.1.eigenvectorUnitary.2.1 hb.1.1.eigenvectorUnitary.2.2),
    weight_rows U T (rotate_uniform hf U T hm.1.1.eigenvectorUnitary.2.2 hb.1.1.eigenvectorUnitary.2.1),
    weight_image U T _ _ (rotate_output R U T _ _ M hm.1.1.spectral_theorem
      hT)⟩

end ParticleLoss.Transport
