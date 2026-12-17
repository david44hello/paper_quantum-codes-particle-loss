/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Detection.Blocks
import Mathlib.Tactic

/-! # Traceless tests and scalar compressions -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Detection
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers ParticleLoss.OneFrame ParticleLoss.Distribution
open scoped ComplexConjugate
variable {q N n K j : ℕ}
variable {W : Fin K → Occ q n → ℂ}

open ParticleLoss.Equality

theorem centered_sum (hn : 1 ≤ n) (W : Fin K → Occ q n → ℂ)
    (H : Occ q 1 → Occ q 1 → ℂ) (ht : (∑ e, H e e) = 0) (x y : Fin K) :
    Compression.compression n (splitLoss q n 1) W H x y =
      ∑ i, ∑ k, H (mode i) (mode k) * block W (OneFrame.unit n i k) x y := by
  rw [modes_sum] at ht
  simp only [uncentered hn,correction,mul_sub,sum_sub_distrib,mul_ite,mul_zero,
    sum_ite_eq,mem_univ,↓reduceIte]
  rw [← Finset.sum_mul,ht,zero_mul,sub_zero]

/-- Degree-one vanishing and orthogonality to all traceless generators. -/
theorem orthogonal_iff (hq : 2 ≤ q) (hn : 1 ≤ n) (hk : 0 < K)
    (W : Fin K → Occ q n → ℂ) :
    A W 1 = 0 ↔ TracelessOrthogonal W := by
  rw [Distribution.vanishing hq hn hk]
  constructor
  · intro h H ht
    have he (i k : Fin q) : ∑ x, block W (OneFrame.unit n i k) x x = 0 :=
      (trace_block W _).symm.trans (h i k)
    simp only [centered_sum hn W H ht]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [sum_comm]
    exact sum_eq_zero fun k _ => by rw [← Finset.mul_sum,he,mul_zero]
  · intro h i k
    obtain ⟨ht,he⟩ := centered_test hq hn W i k
    rw [trace_block,Matrix.trace]
    simp only [diag_apply,he]
    exact h _ ht

/-- One-loss recovery makes each centered compression scalar. -/
theorem detects (hq : 2 ≤ q) (hn : 1 ≤ n) (h : Corrects (splitLoss q n 1) W) (i k : Fin q) :
    ∃ z : ℂ, block W (OneFrame.unit n i k) = z • (1 : Matrix (Fin K) (Fin K) ℂ) := by
  obtain ⟨ht,he⟩ := centered_test hq hn W i k
  obtain ⟨z,hz⟩ := (Compression.symmetric_generators hn h.1).mpr
    (Bound.recovery_common h) _ ht
  refine ⟨z,?_⟩
  ext x y
  rw [he,hz,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split <;> simp

end ParticleLoss.Detection
