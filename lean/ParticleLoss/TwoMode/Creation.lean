/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module
public import ParticleLoss.TwoMode.Hankel
import Mathlib.Tactic

/-! # One particle added to a sliding window -/
@[expose] public section
noncomputable section
namespace ParticleLoss.TwoMode
open Finset
open scoped ComplexConjugate

/-- Unnormalized creation in the two occupations. -/
def createX (n : ℕ) (x : Word) : Word := fun i => ((n:ℂ)+1-i) * x i
def createY (x : Word) : Word := fun i => (i:ℂ) * x (i-1)

/-- The adjoints of creation are scalar multiples of the two slices. -/
theorem createX_pair (n : ℕ) (x y : Word) :
    pair (n+1) (createX n x) y = ((n:ℂ)+1) * pair n x y := by
  unfold pair createX
  rw [sum_range_succ, mul_sum]
  simp only [Nat.cast_add, Nat.cast_one, sub_self, zero_mul, mul_zero, add_zero]
  apply sum_congr rfl
  intro i hi
  have w : weight n i * ((n:ℂ)+1) = weight (n+1) i * ((n:ℂ)+1-i) := by
    have aux := congrArg (fun a : ℕ => (a : ℂ)) (Nat.choose_mul_succ_eq n i)
    simpa only [weight, Nat.cast_mul, Nat.cast_sub (mem_range.mp hi).le, Nat.cast_add,
      Nat.cast_succ, Nat.cast_one] using aux
  linear_combination -x i * conj (y i) * w

theorem createY_pair (n : ℕ) (x y : Word) :
    pair (n+1) (createY x) y = ((n:ℂ)+1) * pair n x (slice true y) := by
  unfold pair createY
  rw [sum_range_succ', mul_sum]
  simp only [slice, Bool.toNat_true, Nat.add_sub_cancel, Nat.cast_zero,
    zero_mul, mul_zero, add_zero]
  apply sum_congr rfl
  intro i _
  have w : ((n:ℂ)+1) * weight n i = weight (n+1) (i+1) * (↑(i+1:ℕ):ℂ) := by
    unfold weight
    exact_mod_cast Nat.add_one_mul_choose_eq n i
  linear_combination -x i * conj (y (i+1)) * w

theorem pair_createX (n : ℕ) (x y : Word) :
    pair (n+1) x (createX n y) = ((n:ℂ)+1) * pair n x y := by
  rw [← pair_conj, createX_pair, map_mul, map_add, map_natCast, map_one, pair_conj]

theorem pair_createY (n : ℕ) (x y : Word) :
    pair (n+1) x (createY y) = ((n:ℂ)+1) * pair n (slice true x) y := by
  rw [← pair_conj, createY_pair, map_mul, map_add, map_natCast, map_one, pair_conj]

def form (n : ℕ) (x y : Word) : ℂ := ((n:ℂ)+1)⁻¹ * pair (n+1) x y

theorem form_conj (n : ℕ) (x y : Word) : conj (form n x y) = form n y x := by
  simp only [form, map_mul, map_inv₀, map_add, map_natCast, map_one, pair_conj]

theorem form_createX (n : ℕ) (x y : Word) :
    form n (createX n x) y = pair n x y := by
  have ne : (n:ℂ)+1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [form, createX_pair, inv_mul_cancel_left₀ ne]

theorem form_createY (n : ℕ) (x y : Word) :
    form n (createY x) y = pair n x (slice true y) := by
  have ne : (n:ℂ)+1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [form, createY_pair, inv_mul_cancel_left₀ ne]

theorem form_xx (n : ℕ) (x y : Word) :
    form (n+1) (createX (n+1) x) (createX (n+1) y) =
      pair (n+1) x y + ((n:ℂ)+1) * pair n x y := by
  have step : createX (n+1) y = fun i => y i + createX n y i := by
    funext i
    unfold createX
    push_cast
    ring
  rw [form_createX, step, pair_add_right, pair_createX]

theorem form_yy (n : ℕ) (x y : Word) :
    form (n+1) (createY x) (createY y) =
      pair (n+1) x y + ((n:ℂ)+1) * pair n (slice true x) (slice true y) := by
  have step : slice true (createY y) = fun i => y i + createY (slice true y) i := by
    funext i
    cases i with
    | zero => simp [slice, createY]
    | succ i =>
      simp only [slice, createY, Bool.toNat_true, Nat.succ_sub_one, Nat.cast_succ]
      ring
  rw [form_createY, step, pair_add_right, pair_createY]

theorem form_xy (n : ℕ) (x y : Word) :
    form (n+1) (createX (n+1) x) (createY y) =
      ((n:ℂ)+1) * pair n (slice true x) y := by
  rw [form_createX, pair_createY]

end ParticleLoss.TwoMode
