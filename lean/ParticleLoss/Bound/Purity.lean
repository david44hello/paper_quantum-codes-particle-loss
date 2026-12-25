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
variable [Fintype A] [Fintype E]

variable {V : Split I A E} {W : Fin K → I → ℂ}
variable {G : E → E → ℂ}

omit [Fintype E] in
theorem gram_pair (hc : Common V W G) (k l : Fin K) :
    (Matrix.of (V (W k)))ᴴ * Matrix.of (V (W l)) =
      if k = l then (Matrix.of G)ᵀ else 0 := by
  ext e f
  have h := hc l k f e
  unfold marginal at h
  by_cases hk : k = l
  · subst l
    simpa only [Matrix.mul_apply, conjTranspose_apply, of_apply, transpose_apply,
      ↓reduceIte, starRingEnd_apply, mul_comm] using h
  · simpa only [Matrix.mul_apply, conjTranspose_apply, of_apply, hk, Ne.symm hk,
      ↓reduceIte, Matrix.zero_apply, starRingEnd_apply, mul_comm] using h

theorem tr_pair (X Y : A → E → ℂ) :
    trace (output X * (output Y)ᴴ) =
      trace (((Matrix.of X)ᴴ * Matrix.of Y) * ((Matrix.of X)ᴴ * Matrix.of Y)ᴴ) := by
  unfold output
  rw [Matrix.mul_assoc, trace_mul_comm (Matrix.of X)]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem tr_transpose (M : Matrix E E ℂ) :
    trace (Mᵀ * (Mᵀ)ᴴ) = trace (M * Mᴴ) := by
  change trace (Mᵀ * (Mᴴ)ᵀ) = _
  exact trace_transpose_mul _ _

theorem survivor_purity (hc : Common V W G) :
    trace (survivorSum V W * (survivorSum V W)ᴴ) =
      (K : ℂ) * trace (Matrix.of G * (Matrix.of G)ᴴ) := by
  simp only [survivorSum, conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, trace_sum,
    tr_pair, gram_pair hc]
  simp [apply_ite, ite_mul, tr_transpose]

variable [Fintype J] [DecidableEq A] [DecidableEq E] {R : J → Matrix E A ℂ} {d : ℝ}

theorem trace_ratio_proof (hf : Further V R d) :
    d * Fintype.card E = (Fintype.card A : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
  calc
    _ = trace (∑ i, R i * (R i)ᴴ) := by rw [hf.uniform, trace_smul, trace_one, smul_eq_mul]
    _ = trace (∑ i, (R i)ᴴ * R i) := by
      rw [trace_sum, trace_sum]
      exact sum_congr rfl fun i _ => trace_mul_comm _ _
    _ = _ := by rw [hf.tp, trace_one]

theorem trace_survivors (hf : Further V R d) (hc : Common V W G) :
    ∑ i, R i * survivorSum V W * (R i)ᴴ = (K : ℂ) • Matrix.of G := by
  have h (k : Fin K) : marginal (V (W k)) (V (W k)) = G := by
    funext e f
    simpa using hc k k e f
  simp only [survivorSum, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]
  simp only [hf.simulate, h, sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

end ParticleLoss.Bound
