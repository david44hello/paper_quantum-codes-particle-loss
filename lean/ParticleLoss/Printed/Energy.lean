/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Printed.Independence
public import ParticleLoss.Printed.Normal
import Mathlib.Tactic

/-! # Positive definiteness of the normalized Hilbert–Schmidt Gram matrix -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Printed
open Finset ParticleLoss.TwoMode ParticleLoss.Symmetric
open scoped ComplexConjugate
variable {M N K n r p j : ℕ}

def combine (j : ℕ) (c : Index j → ℂ) (x : Word) : Word :=
  fun k => ∑ s, c s * act j s x k

theorem norm_expand (j : ℕ) (c : Index j → ℂ) (x : Word) :
    pair (out j) (combine j c x) (combine j c x) =
      ∑ s, ∑ t, c s * conj (c t) * pair (out j) (act j s x) (act j t x) := by
  unfold pair combine
  simp only [map_sum,map_mul,Finset.mul_sum]
  simp only [Finset.sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intros
  ring

theorem average_sum {α : Type} [Fintype α] (M : ℕ) (f : α → Word → ℂ) :
    average M (fun x => ∑ s, f s x) = ∑ s, average M (f s) := by
  unfold average
  simp only [Finset.mul_sum]
  rw [sum_comm]

theorem energy_average (j : ℕ) (c : Index j → ℂ) :
    energy j c = average (4*j) (fun x => pair (out j) (combine j c x) (combine j c x)) := by
  simp_rw [norm_expand]
  unfold energy gram
  simp_rw [← average_mul]
  simp_rw [average_sum]

theorem energy_re (j : ℕ) (c : Index j → ℂ) :
    (energy j c).re = ((↑(4*j:ℕ):ℝ)+1)⁻¹ *
      ∑ i ∈ range (4*j+1), ((4*j).choose i : ℝ) *
        (pair (out j) (combine j c (delta (4*j) i)) (combine j c (delta (4*j) i))).re := by
  rw [energy_average,average]
  have coe : ((↑(4*j:ℕ):ℂ)+1)⁻¹ = (↑((↑(4*j:ℕ):ℝ)+1)⁻¹ : ℂ) := by push_cast; rfl
  rw [coe, Complex.re_ofReal_mul,Complex.re_sum]
  simp [weight, Complex.mul_re]

theorem gram_positive (hj : 1 ≤ j) (c : Index j → ℂ) (hc : c ≠ 0) : 0 < (energy j c).re := by
  rw [energy_re]
  apply mul_pos (by positivity)
  have nn (i : ℕ) (_ : i ∈ range (4*j+1)) :
      0 ≤ ((4*j).choose i : ℝ) *
        (pair (out j) (combine j c (delta (4*j) i)) (combine j c (delta (4*j) i))).re :=
    mul_nonneg (Nat.cast_nonneg _) (pair_nonneg _ _)
  apply lt_of_le_of_ne (sum_nonneg nn)
  intro zero
  have rel : ∑ s, c s • column j s = 0 := by
    funext i k
    have z := (sum_eq_zero_iff_of_nonneg nn).mp zero.symm i (mem_range.mpr i.isLt)
    have wi : ((4*j).choose i : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ i.isLt)).ne'
    have h := pair_vanish ((mul_eq_zero.mp z).resolve_left wi) k (Nat.le_of_lt_succ k.isLt)
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,column,combine] using h
  exact hc (funext (Fintype.linearIndependent_iff.mp (maps_independent hj) c rel))

theorem images_independent (hj : 1 ≤ j) {x : Word} (uniform : Uniform (4*j) (2*j-1) x) :
    LinearIndependent ℂ (vector j x) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c rel s
  by_contra nz
  have pos := gram_positive hj c (fun eq => nz (congrFun eq s))
  have zero (i : ℕ) (hi : i ∈ range (out j+1)) : combine j c x i = 0 := by
    have val := congrFun rel ⟨i,mem_range.mp hi⟩
    simpa only [combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,vector] using val
  have norm : pair (out j) (combine j c x) (combine j c x) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [zero i hi,mul_zero,zero_mul]
  rw [norm_expand] at norm
  simp_rw [gram_identity hj uniform] at norm
  change energy j c = 0 at norm
  rw [norm,Complex.zero_re] at pos
  exact (lt_irrefl _) pos

end ParticleLoss.Printed
