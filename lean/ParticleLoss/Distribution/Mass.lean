/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Distribution.Model
public import ParticleLoss.OneFrame.Statements
import Mathlib.Tactic

/-! # Projection lengths and total mass -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Distribution
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers ParticleLoss.OneFrame
open scoped ComplexConjugate
variable {q N n K j : ℕ}
variable {W : Fin K → Occ q n → ℂ}

theorem hermitian (W : Fin K → Occ q n → ℂ) : (proj W)ᴴ = proj W := by
  rw [proj,conjTranspose_mul,conjTranspose_conjTranspose]

/-- The code matrix has orthonormal columns, giving the self-adjoint
idempotent of trace K. -/
theorem projector (ho : Orth W) :
    (basisMatrix W)ᴴ * basisMatrix W = 1 ∧ (proj W)ᴴ = proj W ∧
    proj W * proj W = proj W ∧ trace (proj W) = K := by
  have hb : (basisMatrix W)ᴴ * basisMatrix W = 1 := by
    ext x y
    rw [Matrix.mul_apply,Matrix.one_apply]
    have hr := ho y x
    simp only [eq_comm (a := y) (b := x)] at hr
    rw [← hr]
    refine sum_congr rfl fun B _ => ?_
    rw [conjTranspose_apply,basisMatrix,of_apply,of_apply,starRingEnd_apply,mul_comm]
  refine ⟨hb,hermitian W,?_,?_⟩
  · rw [proj,← Matrix.mul_assoc,Matrix.mul_assoc _ (basisMatrix W)ᴴ,hb,Matrix.mul_one]
  · rw [proj,trace_mul_comm,hb,trace_one,Fintype.card_fin]

/-- The exact normalization of the squared projection length. -/
theorem length_sq (hq : 2 ≤ q) (hj : j ≤ n) (W : Fin K → Occ q n → ℂ) :
    A W j = ((dimSym q n:ℝ)/K) * (hs (part q n j (proj W)) (part q n j (proj W))).re := by
  rw [A,Layers.pairing hq hj (proj W) _ (eigen hq hj _),← symmetry (proj W),
    ← starRingEnd_apply,Complex.conj_re]

/-- All coefficients in the distance distribution are nonnegative. -/
theorem nonnegative (hq : 2 ≤ q) (hj : j ≤ n) (W : Fin K → Occ q n → ℂ) :
    0 ≤ A W j := by
  rw [length_sq hq hj,hs,trace_mul_comm]
  exact mul_nonneg (by positivity) (Bound.trace_nonneg _)

/-- The scalar component and the sum over all layers. -/
theorem mass (hq : 2 ≤ q) (hk : 0 < K) (ho : Orth W) :
    A W 0 = K ∧ ∑ j ∈ range (n+1), A W j = dimSym q n := by
  obtain ⟨_,he,hm,ht⟩ := projector ho
  have hd := dim_pos (by omega : 1 ≤ q) n
  constructor
  · rw [A,Layers.scalar hq,hs,he,ht,Matrix.mul_smul,Matrix.mul_one,trace_smul,ht,smul_eq_mul]
    have hc : (K:ℂ) / dimSym q n * K = (↑((K:ℝ) / dimSym q n * K) : ℂ) := by push_cast; rfl
    rw [hc,Complex.ofReal_re]
    field_simp
  · simp only [A,hs,he,← Finset.mul_sum,← Complex.re_sum,← trace_sum,
      complete,hm,ht,Complex.natCast_re]
    field_simp

/-- The B coefficient of the actual code is the degree-one transform. -/
theorem transform_code (hq : 2 ≤ q) (hn : 1 ≤ n) (W : Fin K → Occ q n → ℂ) :
    B₁ W = ∑ j ∈ range (n+1), W₁ q n j * A W j := by
  rw [B₁,OneFrame.transform hq hn]
  simp only [hs,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,Complex.re_sum,
    Complex.re_ofReal_mul,A,Finset.mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

end ParticleLoss.Distribution
