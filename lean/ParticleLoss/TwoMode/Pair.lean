/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.TwoMode.Model
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.TwoMode
open Finset
open scoped ComplexConjugate

theorem weight_ne {n i : ℕ} (h : i ≤ n) : weight n i ≠ 0 := by
  unfold weight
  exact_mod_cast (Nat.choose_pos h).ne'

@[simp] theorem conj_weight (n i : ℕ) : conj (weight n i) = weight n i := by
  simp [weight]

theorem pair_conj (n : ℕ) (x y : Word) : conj (pair n x y) = pair n y x := by
  simp only [pair, map_sum, map_mul, conj_weight, starRingEnd_self_apply]
  apply sum_congr rfl
  intros
  ring

/-- Pascal's rule expresses the norm of a symmetric tensor as the sum of
the norms squared of its two slices, with the same identity for pairings. -/
theorem weight_split (n : ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ range (n+2), weight (n+1) i * f i) =
      (∑ i ∈ range (n+1), weight n i * f i) +
      ∑ i ∈ range (n+1), weight n i * f (i+1) := by
  rw [sum_range_succ', sum_range_succ' (fun i => weight n i * f i),
    sum_range_succ (fun i => weight n i * f (i+1)),
    sum_range_succ (fun i => weight (n+1) (i+1) * f (i+1))]
  simp only [weight, Nat.choose_succ_succ', Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
    Nat.choose_self, Nat.choose_zero_right, Nat.cast_add, Nat.cast_zero,
    Nat.cast_one, add_mul, sum_add_distrib]
  ring

theorem pair_split (n : ℕ) (x y : Word) :
    pair (n+1) x y =
      pair n (slice false x) (slice false y) + pair n (slice true x) (slice true y) := by
  simpa only [pair, slice, Bool.toNat_false, Bool.toNat_true, Nat.add_zero, mul_assoc]
    using weight_split n (fun i => x i * conj (y i))

theorem fock_split {N : ℕ} (hN : 1 ≤ N) (x : Word) (b : Bool) (i : ℕ) (hi : i < N) :
    fock (N-1) (slice b x) i =
      (Real.sqrt ((if b then (i:ℝ)+1 else (N:ℝ)-i) / N) : ℂ) * fock N x (i+b.toNat) := by
  obtain _ | n := N
  · omega
  have hp : (0:ℝ) < n + 1 := by positivity
  have coef : ((n.choose i : ℝ)) =
      ((if b then (i:ℝ)+1 else ((n+1:ℕ):ℝ)-i) / ((n+1:ℕ):ℝ)) *
        ((n+1).choose (i+b.toNat) : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero]
      rw [mul_comm (_ - _), ← Nat.cast_sub hi.le]
      exact_mod_cast Nat.choose_mul_succ_eq n i
    · simp only [↓reduceIte, Bool.toNat_true]
      rw [mul_comm ((i:ℝ)+1)]
      exact_mod_cast (Nat.mul_comm _ _).trans (Nat.add_one_mul_choose_eq n i)
  simp only [fock, slice, Nat.add_sub_cancel]
  rw [coef, Real.sqrt_mul (by split <;> simp only [Nat.cast_add,Nat.cast_one] <;>
    have := (show (i : ℝ) ≤ n + 1 by exact_mod_cast hi.le) <;> positivity),
    Complex.ofReal_mul, mul_assoc]

end ParticleLoss.TwoMode
