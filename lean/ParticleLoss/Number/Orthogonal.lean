/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Number.Model
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! # Vanishing trace product of positive matrices -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Number
open Finset Matrix ParticleLoss.Bound ParticleLoss.Spectral
open scoped ComplexConjugate ComplexOrder
variable {A E I J : Type} {K n : ℕ}
variable [Fintype A] [Fintype E] [Fintype J]
variable {V : Split I A E} {W : Fin K → I → ℂ} {G : E → E → ℂ}
variable {R : J → Matrix E A ℂ} {d : ℝ}

open scoped MatrixOrder

theorem product_zero (B C : Matrix A A ℂ) (hb : B.PosSemidef) (hc : C.PosSemidef)
    (ht : trace (B * C) = 0) : B * C = 0 := by
  classical
  obtain ⟨X,hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  obtain ⟨Y,hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hc.nonneg
  change B = Xᴴ * X at hx
  change C = Yᴴ * Y at hy
  rw [hx, hy, ← Matrix.mul_assoc, trace_mul_cycle] at ht
  have h : X * Yᴴ = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simpa only [Matrix.mul_assoc] using ht
  rw [hx,hy, Matrix.mul_assoc, ← Matrix.mul_assoc X, h, Matrix.zero_mul, Matrix.mul_zero]

/-- Positive operators with vanishing trace product have orthogonal ranges. -/
theorem zero_trace (B C : Matrix A A ℂ) (hb : B.PosSemidef) (hc : C.PosSemidef)
    (ht : trace (B * C) = 0) :
    B * C = 0 ∧ ∀ x ∈ LinearMap.range B.mulVecLin, ∀ y ∈ LinearMap.range C.mulVecLin,
      star x ⬝ᵥ y = 0 := by
  have hz := product_zero B C hb hc ht
  refine ⟨hz, ?_⟩
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
  rw [mulVecLin_apply, mulVecLin_apply, star_mulVec, hb.isHermitian.eq, ← dotProduct_mulVec,
    mulVec_mulVec, hz, zero_mulVec, dotProduct_zero]

end ParticleLoss.Number
