/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Transport.Model
public import ParticleLoss.Entropy.Statements
import Mathlib.Tactic

/-! # Kraus matrices under changes of input and output bases -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Transport
open Finset Matrix ParticleLoss.Bound ParticleLoss.Spectral ParticleLoss.Entropy
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} {K : ℕ}
variable [Fintype A] [Fintype E] [Fintype J] [DecidableEq A] [DecidableEq E]
variable {V : Split I A E} {R : J → Matrix E A ℂ} {d : ℝ}

omit [DecidableEq E] in
/-- Trace-preserving Kraus matrices send states to states. -/
theorem density (ht : ∑ k, (R k)ᴴ * R k = 1) (M : Matrix A A ℂ) (hm : Density M) :
    Density (send R M) := by
  refine ⟨posSemidef_sum _ fun k _ => hm.1.mul_mul_conjTranspose_same (R k),?_⟩
  simp only [send, trace_sum, trace_mul_cycle (R _) M]
  rw [← trace_sum, ← Matrix.sum_mul, ht, Matrix.one_mul, hm.2]

theorem cancel_basis {F : Type} (U : Matrix A A ℂ) (hu : U * Uᴴ = 1)
    (Z : Matrix A F ℂ) : U * (Uᴴ * Z) = Z := by
  rw [← Matrix.mul_assoc, hu, Matrix.one_mul]

theorem rotate_tp (hf : Further V R d) (U : Matrix A A ℂ) (T : Matrix E E ℂ)
    (hu : Uᴴ * U = 1) (ht : T * Tᴴ = 1) :
    ∑ k, (inBases U T (R k))ᴴ * inBases U T (R k) = 1 := by
  have h (k : J) : (inBases U T (R k))ᴴ * inBases U T (R k) =
      Uᴴ * ((R k)ᴴ * R k) * U := by
    simp only [inBases, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      cancel_basis T ht]
  simp only [h, ← Matrix.sum_mul, ← Matrix.mul_sum, hf.tp, Matrix.mul_one, hu]

theorem rotate_uniform (hf : Further V R d) (U : Matrix A A ℂ) (T : Matrix E E ℂ)
    (hu : U * Uᴴ = 1) (ht : Tᴴ * T = 1) :
    ∑ k, inBases U T (R k) * (inBases U T (R k))ᴴ = (d : ℂ) • 1 := by
  have h (k : J) : inBases U T (R k) * (inBases U T (R k))ᴴ =
      Tᴴ * (R k * (R k)ᴴ) * T := by
    simp only [inBases, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      cancel_basis U hu]
  simp only [h, ← Matrix.sum_mul, ← Matrix.mul_sum, hf.uniform, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, ht]

theorem rotate_output (R : J → Matrix E A ℂ) (U : Matrix A A ℂ) (T : Matrix E E ℂ)
    (a : A → ℝ) (b : E → ℝ) (M : Matrix A A ℂ)
    (ha : M = U * diagonal (fun i => (a i : ℂ)) * Uᴴ)
    (hb : Tᴴ * send R M * T = diagonal (fun j => (b j : ℂ))) :
    ∑ k, inBases U T (R k) * diagonal (fun i => (a i : ℂ)) * (inBases U T (R k))ᴴ =
      diagonal (fun j => (b j : ℂ)) := by
  rw [← hb, send, Matrix.mul_sum, Matrix.sum_mul]
  apply sum_congr rfl
  intro k _
  simp only [inBases, conjTranspose_mul, conjTranspose_conjTranspose, ha, Matrix.mul_assoc]

end ParticleLoss.Transport
