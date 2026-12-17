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

/-- A uniform power-difference estimate with no division and no limit
argument. Both endpoints lie between zero and twice the mode count. -/
theorem shifted_power {Q X Y D : ℝ} (hQ : 0 < Q) (hD : 0 ≤ D)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hxQ : X ≤ 2*Q) (hyQ : Y ≤ 2*Q)
    (hd : X-Y ≤ D) (d : ℕ) :
    Q * (X^d - Y^d) ≤ d * D * (2*Q)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      Q * (X^(d+1) - Y^(d+1)) =
          Q * (X^d - Y^d) * X + Q * (X-Y) * Y^d := by ring
      _ ≤ (d * D * (2*Q)^d) * (2*Q) + (2*Q) * D * (2*Q)^d := by
        apply add_le_add
        · exact (mul_le_mul_of_nonneg_right ih hx).trans
            (mul_le_mul_of_nonneg_left hxQ (by positivity))
        · apply mul_le_mul _ (pow_le_pow_left₀ hy hyQ d) (by positivity) (by positivity)
          exact (mul_le_mul_of_nonneg_left hd hQ.le).trans
            (mul_le_mul_of_nonneg_right (by linarith) hD)
      _ = _ := by push_cast; ring

theorem relative_error {Q D X : ℝ} (hQ : 0 < Q) (hD : 0 ≤ D) (hd : D ≤ Q) (d : ℕ)
    (lo : (Q-D)^d ≤ X) (hi : X ≤ (Q+D)^d) :
    |X / Q^d - 1| ≤ (d : ℝ)*D*2^d / Q := by
  have hp : 0 < Q^d := by positivity
  have h₁ := shifted_power (X := Q+D) (Y := Q) hQ hD
    (by positivity) hQ.le (by linarith) (by linarith) (by linarith) d
  have h₂ := shifted_power (X := Q) (Y := Q-D) hQ hD
    hQ.le (sub_nonneg.mpr hd) (by linarith) (by linarith) (by linarith) d
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_div_iff₀ hp hQ,
    show |X - Q^d| * Q = |Q * (X - Q^d)| by rw [abs_mul, abs_of_pos hQ, mul_comm],
    abs_le]
  rw [mul_pow] at h₁ h₂
  constructor
  · linarith only [h₂, mul_le_mul_of_nonneg_left lo hQ.le]
  · linarith only [h₁, mul_le_mul_of_nonneg_left hi hQ.le]

theorem squeeze (hq : shift N ≤ q) (hp : 0 < q)
    (lo : t.factorial * (q-shift N)^(N-2*t) ≤ (N-t).factorial * K)
    (hi : (N-t).factorial * K ≤ t.factorial * (q+shift N)^(N-2*t)) :
    |(K : ℝ) / leading q N t - 1| ≤ errorConstant N t / q := by
  have ht : 0 < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have hn : 0 < ((N-t).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (N-t)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hp
  let X : ℝ := ((N-t).factorial : ℝ) * K / t.factorial
  have hratio : (K : ℝ) / leading q N t = X / (q : ℝ)^(N-2*t) := by
    unfold leading X
    field_simp
  rw [hratio]
  apply relative_error hq' (Nat.cast_nonneg (shift N)) (by exact_mod_cast hq)
  · unfold X
    rw [le_div_iff₀ ht, mul_comm, ← Nat.cast_sub hq]
    exact_mod_cast lo
  · unfold X
    rw [div_le_iff₀ ht, mul_comm _ (t.factorial : ℝ)]
    exact_mod_cast hi

end ParticleLoss.Rates
