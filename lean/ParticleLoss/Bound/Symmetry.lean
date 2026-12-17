/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Bound.Model
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Bound
open Finset Matrix
open scoped ComplexConjugate

variable {I A E J : Type} {K : ℕ}
variable [Fintype A] [Fintype E] [Fintype J] [DecidableEq A]

variable {U : Type} {R : J → Matrix E A ℂ}

theorem matrix_tp (hp : ∑ i, (R i)ᴴ * R i = 1) (X : Matrix A U ℂ) :
    ∑ i, (R i * X)ᴴ * (R i * X) = Xᴴ * X := by
  have h (i : J) : (R i * X)ᴴ * (R i * X) = Xᴴ * ((R i)ᴴ * R i) * X := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [h]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hp, Matrix.mul_one]

theorem vector_tp (hp : ∑ i, (R i)ᴴ * R i = 1) (v : A → ℂ) :
    (∑ i, ∑ e, (∑ a, R i e a * v a) * conj (∑ a, R i e a * v a)) =
      ∑ a, v a * conj (v a) := by
  let X : Matrix A Unit ℂ := Matrix.of fun a _ => v a
  have h := congrArg (fun M : Matrix Unit Unit ℂ => M () ()) (matrix_tp hp X)
  simpa only [X, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, of_apply,
    starRingEnd_apply, mul_comm] using h

omit [Fintype A] [Fintype J] [DecidableEq A] in
theorem swap_product (M : Matrix E E ℂ) {c : ℂ} (hu : c * conj c = 1)
    (hs : ∀ i j, M i j = c * M j i) :
    M * Mᴴ = (Mᴴ * M)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, conjTranspose_apply, ← starRingEnd_apply]
  apply sum_congr rfl
  intro k _
  rw [hs i k, hs j k, map_mul, mul_mul_mul_comm, hu, one_mul, mul_comm]

/-- Swapping the last two groups up to a phase is enough to show
that a second partial trace simulates the environment on coherences. -/
theorem simulate_swap (hp : ∑ i, (R i)ᴴ * R i = 1) (X : A → E → ℂ) {c : ℂ}
    (hu : c * conj c = 1) (hs : ∀ i j k, (R i * Matrix.of X) j k =
      c * (R i * Matrix.of X) k j) :
    ∑ i, R i * output X * (R i)ᴴ = Matrix.of (marginal X X) := by
  have h (i : J) : R i * output X * (R i)ᴴ =
      ((R i * Matrix.of X)ᴴ * (R i * Matrix.of X))ᵀ := by
    rw [← swap_product _ hu (hs i)]
    simp only [output, conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [h]
  rw [← Matrix.transpose_sum, matrix_tp hp]
  ext e f
  simp only [marginal, transpose_apply, Matrix.mul_apply, conjTranspose_apply, of_apply,
    starRingEnd_apply, mul_comm]

end ParticleLoss.Bound
