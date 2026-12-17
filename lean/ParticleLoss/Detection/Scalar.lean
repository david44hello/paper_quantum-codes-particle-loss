/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Detection.Orthogonality
import Mathlib.Tactic

/-! # Detection gives equality of the normalized traces -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Detection
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers ParticleLoss.OneFrame ParticleLoss.Distribution
open scoped ComplexConjugate
variable {q N n K j : ℕ}
variable {W : Fin K → Occ q n → ℂ}

theorem scalar_trace (T : Endo q n) {z : ℂ} (h : block W T = z • (1 : Matrix (Fin K) (Fin K) ℂ)) :
    hs (proj W) T = z * K := by
  rw [trace_block,h,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul]

theorem compressed (T : Endo q n) {z : ℂ} (h : block W T = z • (1 : Matrix (Fin K) (Fin K) ℂ)) :
    proj W * T * proj W = z • proj W := by
  calc
    _ = basisMatrix W * block W T * (basisMatrix W)ᴴ := by
      simp only [proj,block,Matrix.mul_assoc]
    _ = _ := by rw [h,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,proj]

theorem detected_term (T : Endo q n) {z : ℂ} (h : block W T = z • (1 : Matrix (Fin K) (Fin K) ℂ)) :
    Complex.normSq (hs (proj W) T) = (K:ℝ) * (hs (proj W) (T * proj W * Tᴴ)).re := by
  have he : trace (proj W * Tᴴ) = star (hs (proj W) T) := by
    rw [hs,← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,trace_mul_comm]
  have ha : hs (proj W) (T * proj W * Tᴴ) = z * star (hs (proj W) T) := by
    rw [hs,Distribution.hermitian,← Matrix.mul_assoc,← Matrix.mul_assoc,compressed T h,
      Matrix.smul_mul,trace_smul,smul_eq_mul,he]
  have hb : (Complex.normSq (hs (proj W) T) : ℂ) = (K:ℂ) * hs (proj W) (T * proj W * Tᴴ) := by
    rw [Complex.normSq_eq_conj_mul_self,ha,scalar_trace T h,starRingEnd_apply]
    ring
  simpa only [Complex.ofReal_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero] using congrArg Complex.re hb

/-- The actual code satisfies the degree-one linear programming equality. -/
theorem equality (hq : 2 ≤ q) (hn : 1 ≤ n) (h : Corrects (splitLoss q n 1) W) :
    A W 1 = (K:ℝ) * B₁ W := by
  have hz (i k : Fin q) : Complex.normSq (hs (proj W) (OneFrame.unit n i k)) =
      (K:ℝ) * (hs (proj W) (OneFrame.unit n i k * proj W * (OneFrame.unit n i k)ᴴ)).re := by
    obtain ⟨_,he⟩ := detects hq hn h i k
    exact detected_term _ he
  rw [norm_formula hq hn,B₁,OneFrame.phi,hs_smul,← Complex.ofReal_inv,Complex.re_ofReal_mul]
  simp only [hz,← Finset.mul_sum,hs_sum,Complex.re_sum]
  ring

end ParticleLoss.Detection
