/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinTrace.Trace
import Mathlib.Tactic

/-! # The adjoint on coherent vectors -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinTrace
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Input
open ParticleLoss.Entropy ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Rotation
open scoped ComplexConjugate
variable {n : ℕ} {U : Power.Modes 2}

theorem loss_ket (n : ℕ) (b : Bool) (z w : ℂ) :
    loss n (bit b) *ᵥ ket (n+1) z w = (if b then z else w) • ket n z w := by
  funext Y
  rw [ket,slice_vector,Pi.smul_apply,smul_eq_mul,ket,physical_entry,Printed.coherent,Printed.coherent]
  have h := index_le Y
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,Bool.toNat_false,Nat.add_zero,
      show n+1-index Y = n-index Y+1 by omega,pow_succ]
    ring
  · simp only [↓reduceIte,Bool.toNat_true,Nat.add_sub_add_right,pow_succ]
    ring

theorem scale_form (X : Op n) (v : H n) (a : ℂ) :
    star (a • v) ⬝ᵥ (X *ᵥ (a • v)) = (conj a * a) * (star v ⬝ᵥ X *ᵥ v) := by
  rw [star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    starRingEnd_apply,mul_assoc]

/-- Coherent testing with no normalization restriction. -/
theorem coherent_test (X : Op n) (z w : ℂ) :
    test (up n X) z w = (conj z * z + conj w * w) * test X z w := by
  have ht (e : Occ 2 1) (v : H (n+1)) :
      star v ⬝ᵥ ((loss n e)ᴴ * X * loss n e) *ᵥ v =
        star (loss n e *ᵥ v) ⬝ᵥ (X *ᵥ (loss n e *ᵥ v)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
  rw [test,up,Matrix.sum_mulVec,dotProduct_sum,← Equiv.sum_comp bits,Fintype.sum_bool]
  simp only [bits,Equiv.ofBijective_apply,ht,loss_ket,↓reduceIte,Bool.false_eq_true,
    scale_form,test,add_mul]

/-- The adjoint test on a unit vector. -/
theorem unit_test (X : Op n) (z w : ℂ) (h : conj z * z + conj w * w = 1) :
    test (up n X) z w = test X z w := by
  rw [coherent_test,h,one_mul]

theorem scaled (n : ℕ) (a z w : ℂ) :
    ket n (a*z) (a*w) = a^n • ket n z w := by
  funext Y
  simp only [ket,physical_entry,Printed.coherent,Pi.smul_apply,smul_eq_mul,mul_pow]
  have h : a ^ index Y * a ^ (n-index Y) = a^n := by
    rw [← pow_add,Nat.add_sub_of_le (index_le Y)]
  linear_combination root n (index Y) * z^index Y * w^(n-index Y) * h

theorem unrestricted (X : Op n)
    (h : ∀ z w : ℂ, conj z * z + conj w * w = 1 → test X z w = 0) (z : ℂ) :
    test X z 1 = 0 := by
  let r : ℝ := Real.sqrt (‖z‖^2+1)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have he : (r : ℂ)^2 = (‖z‖ : ℂ)^2 + 1 := by
    exact_mod_cast (Real.sq_sqrt (show (0:ℝ) ≤ ‖z‖^2+1 by positivity))
  have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let a : ℂ := (r : ℂ)⁻¹
  have hu : conj (a*z) * (a*z) + conj (a*1) * (a*1) = 1 := by
    simp only [a,map_mul,map_inv₀,Complex.conj_ofReal,mul_one]
    rw [mul_mul_mul_comm,Complex.conj_mul',← mul_add_one,← he,← sq,inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ hn)]
  have hs := h _ _ hu
  rw [test,scaled,scale_form] at hs
  have ha : a^n ≠ 0 := pow_ne_zero _ (inv_ne_zero hn)
  exact (mul_eq_zero.mp hs).resolve_left (mul_ne_zero (by simpa using ha : conj (a^n) ≠ 0) ha)

end ParticleLoss.SpinTrace
