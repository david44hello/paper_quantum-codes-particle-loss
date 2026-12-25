/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module
public import ParticleLoss.TwoMode.Purity
import Mathlib.Tactic

/-! # Coordinate representatives for the binomial pairing -/
@[expose] public section
noncomputable section
namespace ParticleLoss.TwoMode
open Finset
open scoped ComplexConjugate

def delta (n i : ℕ) : Word := fun j => if i = j then (weight n i)⁻¹ else 0

theorem pair_delta {n i : ℕ} (x : Word) (hi : i ≤ n) :
    pair n x (delta n i) = x i := by
  unfold pair delta
  simp only [apply_ite, map_inv₀, conj_weight, map_zero, mul_zero,
    sum_ite_eq, mem_range, Nat.lt_succ_iff, hi, ↓reduceIte]
  field_simp [weight_ne hi]

theorem delta_pair {n i : ℕ} (x : Word) (hi : i ≤ n) :
    pair n (delta n i) x = conj (x i) := by
  rw [← pair_conj, pair_delta x hi]

theorem pair_add_right (n : ℕ) (x y z : Word) :
    pair n x (fun i => y i + z i) = pair n x y + pair n x z := by
  simp only [pair, map_add, mul_add, sum_add_distrib]

theorem pair_scale_right (n : ℕ) (x y : Word) (a : ℂ) :
    pair n x (fun i => a * y i) = pair n x y * conj a := by
  simp only [pair, map_mul, sum_mul]
  apply sum_congr rfl
  intros
  ring

theorem pair_sub (n : ℕ) (x y z t : Word) :
    pair n (fun i => x i - y i) (fun i => z i - t i) =
      pair n x z - pair n x t - pair n y z + pair n y t := by
  simp only [pair, map_sub, mul_sub, sub_mul, sum_sub_distrib]
  ring

theorem weight_ratio_left (n i : ℕ) (hi : i ≤ n) :
    weight n i * (weight (n+1) i)⁻¹ = ((n:ℂ)+1-i)/(n+1) := by
  have h : weight n i * ((n:ℂ)+1) = weight (n+1) i * ((n:ℂ)+1-i) := by
    unfold weight
    have e := congrArg (fun a : ℕ => (a : ℂ)) (Nat.choose_mul_succ_eq n i)
    simpa only [Nat.cast_mul, Nat.cast_sub (Nat.le_succ_of_le hi), Nat.cast_add,
      Nat.cast_succ, Nat.cast_one] using e
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  field_simp [weight_ne (Nat.le_succ_of_le hi)]
  linear_combination h

theorem weight_ratio_right (n i : ℕ) (hi : i ≤ n) :
    weight n i * (weight (n+1) (i+1))⁻¹ = ((i:ℂ)+1)/(n+1) := by
  have h : weight n i * ((n:ℂ)+1) = weight (n+1) (i+1) * ((i:ℂ)+1) := by
    unfold weight
    rw [mul_comm]
    exact_mod_cast Nat.add_one_mul_choose_eq n i
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  field_simp [weight_ne (Nat.succ_le_succ hi)]
  linear_combination h

theorem sum_weight_ratio (n : ℕ) (d : Bool) :
    (∑ r ∈ range (n+1), weight n r * (weight (n+1) (r+d.toNat))⁻¹) =
      ((n:ℂ)+2)/2 := by
  have h : (∑ i ∈ range (n+1), (i:ℂ)) * 2 = ((n:ℂ)+1)*n := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show (∑ i ∈ range (n+1), i)*2 = (n+1)*n by
      simpa using Finset.sum_range_id_mul_two (n+1))
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  cases d
  · simp only [Bool.toNat_false, Nat.add_zero]
    rw [sum_congr rfl (fun i hi => weight_ratio_left n i (Nat.le_of_lt_succ (mem_range.mp hi)))]
    rw [← sum_div, sum_sub_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
    field_simp
    linear_combination -h
  · simp only [Bool.toNat_true]
    rw [sum_congr rfl (fun i hi => weight_ratio_right n i (Nat.le_of_lt_succ (mem_range.mp hi)))]
    rw [← sum_div, sum_add_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
    field_simp
    linear_combination h

end ParticleLoss.TwoMode
