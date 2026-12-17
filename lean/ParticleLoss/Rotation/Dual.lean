/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Rotation.Spin
import Mathlib.Tactic

/-! # The alternating form and its symmetric powers -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Rotation
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Power
open ParticleLoss.SectorAction ParticleLoss.Covariance
open scoped ComplexConjugate
variable {n m : ℕ} {U : Modes 2}

theorem J_unitary : Jᴴ * J = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.mul_apply, Fin.sum_univ_two]

theorem transpose_unitary (h : Uᴴ * U = 1) : Uᵀᴴ * Uᵀ = 1 := by
  rw [conjTranspose_transpose_eq_transpose_conjTranspose,← transpose_mul,
    mul_eq_one_comm.mp h, transpose_one]

/-- The invariant alternating form on the one-particle space. -/
theorem symplectic (h : SU U) : U * J * Uᵀ = J := by
  have he : U * J * Uᵀ = U.det • J := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J,Matrix.mul_apply,Fin.sum_univ_two,det_fin_two] <;> ring
  rw [he,h.2,one_smul]

theorem embed_real (n : ℕ) :
    (embed (Tensor.symmetric (q := 2) (N := n)) n)ᵀ =
    (embed (Tensor.symmetric (q := 2) (N := n)) n)ᴴ := by
  ext i j
  simp only [embed,transpose_apply,of_apply,Raw.entry,conjTranspose_apply,← starRingEnd_apply,
    sym_at, factor, map_mul,Nested.conj_scale,Complex.conj_ofReal]
  split <;> simp

theorem transposed (U : Modes 2) (n : ℕ) : (sym U n)ᵀ = sym Uᵀ n := by
  have he : (tensor U n)ᵀ = tensor Uᵀ n := by ext; rfl
  have ht := embed_real n
  simp only [sym,sector,transpose_mul,he,← ht,transpose_transpose,Matrix.mul_assoc]

/-- The signed reversal is a real unitary. -/
theorem reversal (n : ℕ) :
    (reverse n)ᴴ * reverse n = 1 ∧ (reverse n)ᴴ = (reverse n)ᵀ := by
  have he : Jᴴ = Jᵀ := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  refine ⟨(symmetric_laws J_unitary n J).1,?_⟩
  rw [reverse,transposed]
  change (sector (Tensor.symmetric (q := 2) (N := n)) n J)ᴴ = _
  rw [← Linkage.adjoint,he]
  rfl

theorem inter (h : SU U) (n : ℕ) :
    sym U n * reverse n = reverse n * (sym U n).map star := by
  have ht := transpose_unitary h.1
  have he : sym U n * reverse n * (sym U n)ᵀ = reverse n := by
    rw [reverse,transposed,← (symmetric_laws J_unitary n U).2,
      ← (symmetric_laws ht n (U*J)).2, symplectic h]
  have hu := (symmetric_laws h.1 n U).1
  have hr : (sym U n)ᵀ * (sym U n).map star = 1 := by
    rw [← Matrix.conjTranspose_transpose, ← transpose_mul,hu,transpose_one]
  have k := congrArg (fun M => M * (sym U n).map star) he
  rw [Matrix.mul_assoc _ (sym U n)ᵀ,hr,Matrix.mul_one] at k
  exact k

/-- Intertwining with the complex dual and its transpose form. -/
theorem dual (h : SU U) (n : ℕ) :
    sym U n * reverse n = reverse n * (sym U n).map star ∧
    (sym U n)ᵀ * reverse n = reverse n * (sym U n)ᴴ := by
  refine ⟨inter h n,?_⟩
  have ht : SU Uᵀ := ⟨transpose_unitary h.1,by rw [det_transpose,h.2]⟩
  have he := inter ht n
  rw [← transposed, ← Matrix.transpose_conjTranspose, transpose_transpose] at he
  exact he

end ParticleLoss.Rotation
