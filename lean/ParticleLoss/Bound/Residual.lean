/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Bound.Purity
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Bound
open Finset Matrix
open scoped ComplexConjugate

variable {I A E J : Type} {K : ℕ}
variable [Fintype A] [Fintype E] [Fintype J] [DecidableEq A] [DecidableEq E]

variable {V : Split I A E} {W : Fin K → I → ℂ}
variable {R : J → Matrix E A ℂ} {d : ℝ} {G : E → E → ℂ}

theorem tr_left (hf : Further V R d) (B : Matrix A A ℂ) :
    (∑ i, trace (R i * B * (R i * B)ᴴ)) = trace (B * Bᴴ) := by
  have h (i : J) : trace (R i * B * (R i * B)ᴴ) =
      trace ((R i)ᴴ * R i * (B * Bᴴ)) := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, trace_mul_comm _ (R i)ᴴ]
    simp only [Matrix.mul_assoc]
  simp_rw [h]
  rw [← trace_sum, ← Matrix.sum_mul, hf.tp, Matrix.one_mul]

theorem tr_right (hf : Further V R d) (M : Matrix E E ℂ) :
    (∑ i, trace (M * R i * (M * R i)ᴴ)) = (d : ℂ) * trace (M * Mᴴ) := by
  have h (i : J) : M * R i * (M * R i)ᴴ = M * (R i * (R i)ᴴ) * Mᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [h]
  rw [← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hf.uniform, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, trace_smul, smul_eq_mul]

theorem tr_cross (hf : Further V R d) (hc : Common V W G) :
    (∑ i, trace (R i * survivorSum V W * (Matrix.of G * R i)ᴴ)) =
      (K : ℂ) * trace (Matrix.of G * (Matrix.of G)ᴴ) := by
  simp only [conjTranspose_mul, ← Matrix.mul_assoc]
  rw [← trace_sum, ← Matrix.sum_mul, trace_survivors hf hc, Matrix.smul_mul,
    trace_smul, smul_eq_mul]

theorem tr_cross' (hf : Further V R d) (hc : Common V W G) :
    (∑ i, trace (Matrix.of G * R i * (R i * survivorSum V W)ᴴ)) =
      (K : ℂ) * trace (Matrix.of G * (Matrix.of G)ᴴ) := by
  have h := congrArg star (tr_cross hf hc)
  simpa only [star_sum, star_mul, star_natCast, ← trace_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose, mul_comm] using h

theorem residual_proof (hf : Further V R d) (hc : Common V W G) :
    (∑ i, trace (defect R (survivorSum V W) G i * (defect R (survivorSum V W) G i)ᴴ)) =
      ((d : ℂ) - K) * trace (Matrix.of G * (Matrix.of G)ᴴ) := by
  simp only [defect, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub,
    sum_sub_distrib]
  rw [tr_left hf, survivor_purity hc, tr_cross hf hc, tr_cross' hf hc, tr_right hf]
  ring

end ParticleLoss.Bound
