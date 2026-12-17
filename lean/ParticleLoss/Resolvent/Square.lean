/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Resolvent.Model
import Mathlib.Tactic

/-! # Quadratic maximization, including vanishing spectral entries -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Resolvent
open Finset Matrix MeasureTheory ParticleLoss.Transport
open scoped ComplexConjugate ComplexOrder
variable {A E : Type} [Fintype A] [Fintype E] {d : ℝ}

theorem kernel_mul (s a b w : ℝ) (h1 : s < 1)
    (hs : b = 0 → w * a = 0) :
    w * kernel a b s = w * ((1-s) * (a-b)^2 / denominator s a b) := by
  by_cases hz : a = 0
  · subst a
    by_cases he : b = 0
    · simp [he,kernel,denominator]
    have h : 0 < 1-s := sub_pos.mpr h1
    simp only [kernel, ite_true, denominator, mul_zero, zero_add, zero_sub, neg_sq]
    field_simp
  by_cases he : b = 0
  · rw [(mul_eq_zero.mp (hs he)).resolve_right hz, zero_mul, zero_mul]
  simp [kernel,hz,he]

theorem expand (z x : ℂ) (c : ℝ) :
    Complex.normSq (x - (c : ℂ) * z) =
      Complex.normSq x + c^2 * Complex.normSq z - 2*c*(conj x * z).re := by
  rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal, map_mul,
    Complex.conj_ofReal]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Exact completion of the square for a test matrix entry. -/
theorem square (s a b : ℝ) (h0 : 0 < s) (h1 : s < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (z x : ℂ) (hs : b = 0 → Complex.normSq z * a = 0) :
    Complex.normSq z * kernel a b s - gain s a b z x =
      (1-s) * denominator s a b * Complex.normSq (x - optimal s a b z) := by
  rw [kernel_mul s a b _ h1 hs, gain, optimal, expand]
  have h : 0 ≤ 1-s := sub_nonneg.mpr h1.le
  by_cases hd : denominator s a b = 0
  · have hz := (add_eq_zero_iff_of_nonneg (mul_nonneg h0.le ha) (mul_nonneg h hb)).mp hd
    have ea := (mul_eq_zero.mp hz.1).resolve_left h0.ne'
    have eb := (mul_eq_zero.mp hz.2).resolve_left (sub_pos.mpr h1).ne'
    simp [hd,ea,eb,denominator]
  field_simp
  ring

/-- A valid transition has no weight from a positive input to a zero output. -/
theorem support (w : E → A → ℝ) (a : A → ℝ) (b : E → ℝ) (hw : Moves w d a b)
    (ha : ∀ i, 0 ≤ a i) (j : E) (i : A) (hz : b j = 0) :
    w j i * a i = 0 := by
  exact (sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hw.nonneg j k) (ha k))).mp
    ((hw.send j).trans hz) i (mem_univ i)

end ParticleLoss.Resolvent
