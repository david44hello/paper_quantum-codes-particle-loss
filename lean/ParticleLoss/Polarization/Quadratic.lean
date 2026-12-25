/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Polarization.Model
public import ParticleLoss.Nested.Marginal
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Polarization
open Finset Nested
open scoped ComplexConjugate

variable {q N t K : ℕ} {I A E : Type} [Fintype I] [Fintype A]

def quad (M : Fin K → Fin K → ℂ) (x : Fin K → ℂ) :=
  ∑ i, ∑ j, x i * conj (x j) * M i j

def pairTest (k l : Fin K) (a b : ℂ) (i : Fin K) : ℂ :=
  (if i = k then a else 0) + (if i = l then b else 0)

theorem pair_norm {k l : Fin K} (hne : k ≠ l) (a b : ℂ) :
    (∑ i, pairTest k l a b i * conj (pairTest k l a b i)) = a * conj a + b * conj b := by
  simp [pairTest, add_mul, ite_mul, sum_add_distrib, hne, Ne.symm hne]

theorem pair_quad (M : Fin K → Fin K → ℂ) (k l : Fin K) (a b : ℂ) :
    quad M (pairTest k l a b) =
      a * conj a * M k k + a * conj b * M k l + b * conj a * M l k + b * conj b * M l l := by
  have row (i : Fin K) : (∑ j, pairTest k l a b i * conj (pairTest k l a b j) * M i j) =
      pairTest k l a b i * (conj a * M i k + conj b * M i l) := by
    simp only [mul_assoc, ← mul_sum]
    congr 1
    have hconj (b : ℂ) (i j : Fin K) :
        conj (if i = j then b else 0) = if i = j then conj b else 0 := by
      by_cases hij : i = j <;> simp [hij]
    simp only [pairTest, map_add, add_mul, hconj, ite_mul, zero_mul,
      sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  unfold quad
  simp_rw [row]
  simp only [pairTest, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  ring

theorem polarize (M : Fin K → Fin K → ℂ) (z : ℂ)
    (h : ∀ x, (∑ i, x i * conj (x i)) = 1 → quad M x = z) :
    ∀ k l, M k l = if k = l then z else 0 := by
  have diag (k : Fin K) : M k k = z := by
    have h' := h (pairTest k k 1 0) (by simp [pairTest])
    simpa [pair_quad] using h'
  intro k l
  by_cases he : k = l
  · subst l; simpa using diag k
  rw [ite_eq_right he]
  have hs : scale 2 * scale 2 = (2 : ℂ)⁻¹ := by simpa using scale_sq 2
  have phase (c : ℂ) (hc : c * conj c = 1) :
      conj c * M k l + c * M l k = 0 := by
    have hnorm : (∑ i, pairTest k l (scale 2) (scale 2*c) i *
        conj (pairTest k l (scale 2) (scale 2*c) i)) = 1 := by
      rw [pair_norm he, map_mul, conj_scale, mul_mul_mul_comm (scale 2) c, hc, hs]
      norm_num
    have hh := h _ hnorm
    have hprod : scale 2 * c * (scale 2 * conj c) = (2 : ℂ)⁻¹ := by
      rw [mul_mul_mul_comm, hc, mul_one, hs]
    rw [pair_quad, map_mul, conj_scale, diag k, diag l, hprod, hs, ← mul_assoc (scale 2)
      (scale 2) (conj c), hs, mul_right_comm (scale 2) c (scale 2), hs] at hh
    linear_combination 2 * hh
  have hr : M k l + M l k = 0 := by simpa using phase 1 (by simp)
  have hi : Complex.I * (M l k - M k l) = 0 := by
    have h' := phase Complex.I (by simp)
    rw [Complex.conj_I] at h'
    linear_combination h'
  have hd := (mul_eq_zero.mp hi).resolve_left Complex.I_ne_zero
  linear_combination (hr - hd) / 2

theorem encode_norm {W : Fin K → I → ℂ} (ho : Orth W) (x : Fin K → ℂ) :
    (∑ i, encode W x i * conj (encode W x i)) = ∑ k, x k * conj (x k) := by
  have h := marginal_combination (fun k i (_ : Unit) => W k i) x x () ()
  unfold Orth at ho
  simpa only [marginal, encode, ho, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
    ↓reduceIte] using h

end ParticleLoss.Polarization
