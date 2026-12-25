/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Spectral.Model
import Mathlib.Tactic

/-! # The two positive marginals of a purification -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Spectral
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate ComplexOrder
variable {A E I : Type} {K : ℕ}
variable [Fintype A] [Fintype E]
variable {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}

/-- The two Gram matrices of the purification, with the transpose required by
the convention linear in the first argument. -/
theorem gram (hc : Common V W G) :
    columns V W * (columns V W)ᴴ = survivorSum V W ∧
    (columns V W)ᴴ * columns V W = copies K (Matrix.of G)ᵀ := by
  constructor
  · ext a b
    simp only [columns, survivorSum, output, Matrix.sum_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, conjTranspose_apply, of_apply]
  · ext ⟨k,e⟩ ⟨l,f⟩
    change ((Matrix.of (V (W k)))ᴴ * Matrix.of (V (W l))) e f =
      if k = l then (Matrix.of G)ᵀ e f else 0
    rw [gram_pair hc]
    split <;> rfl

theorem inv_card_nonneg (K : ℕ) : 0 ≤ (K : ℂ)⁻¹ := by
  exact Complex.ofReal_natCast K ▸
    show 0 ≤ ((K : ℝ) : ℂ)⁻¹ by rw [← Complex.ofReal_inv, Complex.zero_le_real]; positivity

/-- The normalized survivor and common environmental matrices are positive
and have unit trace. -/
theorem states [Fintype I] (hn : Normalized V) (hw : Orth W)
    (hc : Common V W G) (hp : 0 < K) :
    (Matrix.of G).PosSemidef ∧ trace (Matrix.of G) = 1 ∧
    (rho V W).PosSemidef ∧ trace (rho V W) = 1 := by
  have htr := common_trace hn hw hc hp
  have hK : (K : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have pair (k : Fin K) : (Matrix.of (V (W k)))ᴴ * Matrix.of (V (W k)) =
      (Matrix.of G)ᵀ := by rw [gram_pair hc, ite_eq_left rfl]
  refine ⟨?_, htr, ?_, ?_⟩
  · rw [← posSemidef_transpose_iff, ← pair ⟨0,hp⟩]
    exact posSemidef_conjTranspose_mul_self _
  · rw [rho, ← (gram hc).1]
    exact (posSemidef_self_mul_conjTranspose _).smul (inv_card_nonneg K)
  · have t (k : Fin K) : trace (output (V (W k))) = 1 := by
      rw [output, trace_mul_comm, pair, trace_transpose, htr]
    rw [rho, trace_smul, survivorSum, trace_sum]
    simp only [t, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul,
      inv_mul_cancel₀ hK]

end ParticleLoss.Spectral
