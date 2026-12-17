/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.TwoMode.Dual
import Mathlib.Tactic

/-! # A squared residual for the dimension bound, including singular loss matrices -/
@[expose] public section
noncomputable section
namespace ParticleLoss.TwoMode
open Finset
open scoped ComplexConjugate

abbrev Rows := ℕ → Bool → Word

def actual {K : ℕ} (C : Encoder K) : Rows := fun r b => survivor C (r+b.toNat)

def expected (n : ℕ) (G : Gram) : Rows :=
  fun r b j => ∑ d, G b d * delta (n+1) (r+d.toNat) j

def mixed (n : ℕ) (S T : Rows) : ℂ :=
  ∑ r ∈ range (n+1), ∑ b, weight n r * pair (n+1) (S r b) (T r b)

variable {n K : ℕ} {C : Encoder K} {G : Gram}

theorem expected_pair (x : Word) (G : Gram) (r : ℕ) (b : Bool) (hr : r ≤ n) :
    pair (n+1) x (expected n G r b) = ∑ d, x (r+d.toNat) * conj (G b d) := by
  unfold expected
  simp only [Fintype.sum_bool]
  rw [pair_add_right, pair_scale_right, pair_scale_right]
  rw [pair_delta x (show r+true.toNat ≤ n+1 from Nat.succ_le_succ hr),
    pair_delta x (show r+false.toNat ≤ n+1 from Nat.le_succ_of_le hr)]

theorem expected_at (n : ℕ) (G : Gram) (r : ℕ) (b d : Bool) :
    expected n G r b (r+d.toNat) = G b d * (weight (n+1) (r+d.toNat))⁻¹ := by
  cases d <;> simp [expected, delta]

theorem mixed_conj (n : ℕ) (S T : Rows) : conj (mixed n S T) = mixed n T S := by
  simp only [mixed, map_sum, map_mul, conj_weight, pair_conj]

theorem mixed_actual (h : Flat (n+2) C G) :
    mixed n (actual C) (actual C) = K * purity G := by
  rw [← survivor_purity (n := n+1) h]
  rw [weight_split n (fun i => pair (n+1) (survivor C i) (survivor C i))]
  simp [mixed, actual, sum_add_distrib, add_comm]

theorem mixed_expected (n : ℕ) (S : Rows) (G : Gram) :
    mixed n S (expected n G) = ∑ b, ∑ d,
      (∑ r ∈ range (n+1), weight n r * S r b (r+d.toNat)) * conj (G b d) := by
  unfold mixed
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [expected_pair _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hr))]
  simp only [mul_sum, mul_assoc]

theorem mixed_cross (h : Flat (n+2) C G) :
    mixed n (actual C) (expected n G) = K * purity G := by
  rw [mixed_expected]
  simp only [actual, survivor_marginal h, purity, mul_sum, mul_assoc]

theorem expected_norm (n : ℕ) (G : Gram) :
    mixed n (expected n G) (expected n G) = ((n:ℂ)+2)/2 * purity G := by
  rw [mixed_expected]
  unfold purity
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  rw [← sum_weight_ratio n d, sum_mul, sum_mul]
  apply sum_congr rfl
  intro r _
  rw [expected_at]
  ring

theorem residual_eq (h : Flat (n+2) C G) :
    mixed n (actual C - expected n G) (actual C - expected n G) =
      (((n:ℂ)+2)/2 - K) * purity G := by
  have sub (S T : Rows) : mixed n (S-T) (S-T) =
      mixed n S S - mixed n S T - mixed n T S + mixed n T T := by
    unfold mixed
    simp only [Pi.sub_apply, Pi.sub_def, pair_sub, mul_add, mul_sub,
      sum_add_distrib, sum_sub_distrib]
  have pc : conj (purity G) = purity G := by
    simp [purity, mul_comm]
  rw [sub, mixed_actual h, ← mixed_conj n (actual C) (expected n G), mixed_cross h,
    expected_norm, map_mul, map_natCast, pc]
  ring

end ParticleLoss.TwoMode
