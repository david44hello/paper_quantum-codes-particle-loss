/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module
public import ParticleLoss.TwoMode.Bound
import Mathlib.Tactic

/-! # Balance and the centered projector -/
@[expose] public section
noncomputable section
namespace ParticleLoss.TwoMode
open Finset
open scoped ComplexConjugate
variable {N K n : ℕ} {C : Encoder K} {G : Gram}

theorem balance (hN : 3 ≤ N) (eq : 2*K = N) (orth : Orthonormal N C) (h : Flat N C G) :
    ∀ b d, G b d = if b = d then 1/2 else 0 := by
  obtain _ | _ | n := N
  · omega
  · omega
  have tr := flat_trace orth h ⟨0, by omega⟩
  have agree (i : ℕ) (hi : i ≤ n+1) : expected n G 0 true i = expected n G 1 false i :=
    (perfect_rows eq h 0 (by omega) true i hi).symm.trans (perfect_rows eq h 1 (by omega) false i hi)
  have a := agree 0 (by omega)
  have b := agree 1 (by omega)
  have c := agree 2 (by omega)
  simp [expected, delta, weight_ne (show 2 ≤ n+1 by omega), weight_ne (show 1 ≤ n+1 by omega),
    weight_ne (show 0 ≤ n+1 by omega)] at a b c
  have same : G true true = G false false := b
  intro x y
  cases x <;> cases y <;> simp [a,c,same] <;> linear_combination tr / 2 - same / 2

theorem uniform_survivor (eq : 2*K = n+2) (h : Flat (n+2) C G)
    (uni : ∀ b d, G b d = if b = d then 1/2 else 0)
    (i j : ℕ) (hi : i ≤ n+1) (hj : j ≤ n+1) :
    survivor C i j = 1/2 * delta (n+1) i j := by
  have at_row (r : ℕ) (hr : r ≤ n) (b : Bool) :
      survivor C (r+b.toNat) j = 1/2 * delta (n+1) (r+b.toNat) j := by
    rw [perfect_rows eq h r hr b j hj]
    cases b <;> simp [expected, uni]
  cases i with
  | zero => exact at_row 0 (by omega) false
  | succ i => exact at_row i (by omega) true

theorem delta_split (n i j : ℕ) (hi : i ≤ n) :
    delta (n+1) i j + delta (n+1) (i+1) (j+1) =
      (((n:ℂ)+2)/(n+1)) * delta n i j := by
  by_cases e : i = j
  · subst j
    simp only [delta, ↓reduceIte]
    apply mul_left_cancel₀ (weight_ne hi)
    rw [mul_add, weight_ratio_left n i hi, weight_ratio_right n i hi,
      mul_left_comm, mul_inv_cancel₀ (weight_ne hi), mul_one, ← add_div]
    ring
  · simp [delta, e]

theorem centered_eq (N : ℕ) (C : Encoder K) (i j : ℕ) :
    centered N C i j = projector C i j - (K : ℂ)/(N+1) * delta N i j := by
  by_cases e : i=j
  · simp [centered,delta,e,div_eq_mul_inv,mul_assoc,mul_comm]
  · simp [centered,delta,e]

theorem centered_recurrence (hN : 3 ≤ N) (eq : 2*K = N)
    (orth : Orthonormal N C) (h : Flat N C G) :
    ∀ i < N, ∀ j < N, centered N C i j + centered N C (i+1) (j+1) = 0 := by
  obtain _ | _ | n := N
  · omega
  · omega
  intro i hi j hj
  have u := uniform_survivor eq h (balance hN eq orth h) i j (by omega) (by omega)
  rw [centered_eq, centered_eq, sub_add_sub_comm, ← survivor_eq, u, ← mul_add,
    delta_split (n+1) i j (by omega)]
  have coeff : (K:ℂ) / (↑(n+2)+1) * (((↑(n+1):ℂ)+2)/(↑(n+1)+1)) = 1/2 := by
    have hk : (2:ℂ)*K = n+2 := by exact_mod_cast eq
    push_cast
    have a : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
    have b : (n:ℂ)+2+1 ≠ 0 := by exact_mod_cast (show n+2+1 ≠ 0 by omega)
    rw [show (n:ℂ)+1+2 = n+2+1 by ring, show (n:ℂ)+1+1 = n+2 by ring]
    field_simp
    linear_combination hk
  rw [← mul_assoc, coeff, sub_self]

end ParticleLoss.TwoMode
