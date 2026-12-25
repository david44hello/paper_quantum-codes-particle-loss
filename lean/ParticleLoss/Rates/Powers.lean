/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Rates.Model
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Rates
open Finset Nested Progression
open scoped ComplexConjugate

variable {q u m N t K : ℕ}

theorem falling_ratio (q : ℕ) (hh : 2*t < N) :
    t.factorial * (q-t).descFactorial (N-2*t) * q.choose t =
      (N-t).factorial * q.choose (N-t) := by
  have h := Nat.descFactorial_mul_descFactorial (n := q) (by omega : t ≤ N-t)
  rw [show N-t-t = N-2*t by omega, Nat.descFactorial_eq_factorial_mul_choose q t,
    Nat.descFactorial_eq_factorial_mul_choose q (N-t)] at h
  rw [← h]
  ring

theorem rising_ratio (q : ℕ) (hh : 2*t < N) :
    t.factorial * (q+t).ascFactorial (N-2*t) * (q+t-1).choose t =
      (N-t).factorial * (q+(N-t)-1).choose (N-t) := by
  have h := Nat.ascFactorial_mul_ascFactorial q t (N-2*t)
  rw [show t+(N-2*t) = N-t by omega, Nat.ascFactorial_eq_factorial_mul_choose' q t,
    Nat.ascFactorial_eq_factorial_mul_choose' q (N-t)] at h
  rw [← h]
  ring

theorem upper_free (hq : N ≤ q) (hh : 2*t < N)
    (hi : K * q.choose t ≤ q.choose (N-t)) :
    (N-t).factorial * K ≤ t.factorial * (q+shift N)^(N-2*t) := by
  have h : (N-t).factorial * K ≤ t.factorial * (q-t).descFactorial (N-2*t) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : t ≤ q))
    rw [falling_ratio q hh, mul_assoc]
    exact Nat.mul_le_mul_left _ hi
  exact h.trans (Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow _ _).trans
    (Nat.pow_le_pow_left (by omega) _)))

theorem upper_boson (ht : 1 ≤ t) (hq : N ≤ q) (hh : 2*t < N)
    (hi : K * (q+t-1).choose t ≤ (q+(N-t)-1).choose (N-t)) :
    (N-t).factorial * K ≤ t.factorial * (q+shift N)^(N-2*t) := by
  have h : (N-t).factorial * K ≤ t.factorial * (q+t).ascFactorial (N-2*t) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : t ≤ q+t-1))
    rw [rising_ratio q hh, mul_assoc]
    exact Nat.mul_le_mul_left _ hi
  apply h.trans
  apply Nat.mul_le_mul_left
  have hpow := Nat.ascFactorial_le_pow_add (q+t-1) (N-2*t)
  rw [show q+t-1+1 = q+t by omega] at hpow
  exact hpow.trans (Nat.pow_le_pow_left (by unfold shift; omega) _)

theorem power_bounds_proof (ht : 1 ≤ t) (hh : 2*t < N) (hu : N ≤ u) (huq : u ≤ q)
    (gap : q-u < modulus N) (kind : Kind)
    (lo : u.choose (N-t) ≤ K * u.choose t) (hi : K * dim q t kind ≤ dim q (N-t) kind) :
    t.factorial * (q-shift N)^(N-2*t) ≤ (N-t).factorial * K ∧
    (N-t).factorial * K ≤ t.factorial * (q+shift N)^(N-2*t) := by
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : t ≤ u))
    calc
      _ ≤ t.factorial * (u-t).descFactorial (N-2*t) * u.choose t := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_left
        exact (Nat.pow_le_pow_left (by unfold shift; omega) _).trans
          (Nat.pow_sub_le_descFactorial (u-t) (N-2*t))
      _ = _ := falling_ratio u hh
      _ ≤ (N-t).factorial * K * u.choose t := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ lo
  · cases kind with
    | fermion => exact upper_free (hu.trans huq) hh hi
    | hardCore => exact upper_free (hu.trans huq) hh hi
    | boson => exact upper_boson ht (hu.trans huq) hh hi

end ParticleLoss.Rates
