/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Comparison.Rounding
public import ParticleLoss.Rates.Statements
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Comparison
open Finset Nested Progression Rates
open scoped ComplexConjugate

variable {q u m N t K : ℕ}

theorem round_estimate {Q L X G c b F : ℝ} (hq : 0 < Q) (hl : 0 < L) (hc : 0 < c)
    (hmin : Q ≤ F*L) (h₀ : X ≤ c*G) (h₁ : c*G < X+c)
    (hx : |X/L-1| ≤ b/Q) : |G/(L/c)-1| ≤ (b+c*F)/Q := by
  have hsum : G/(L/c)-1 = X/L-1 + (c*G-X)/L := by field_simp; ring
  have he : |(c*G-X)/L| ≤ c*F/Q := by
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₀) hl.le), div_le_div_iff₀ hl hq]
    calc
      _ ≤ c * Q := mul_le_mul_of_nonneg_right (by linarith) hq.le
      _ ≤ c * (F*L) := mul_le_mul_of_nonneg_left hmin hc.le
      _ = _ := by ring
  rw [hsum, add_div]
  exact (abs_add_le _ _).trans (add_le_add hx he)

theorem minimum_leading (hp : 0 < q) (hh : 2*t < N) :
    (q : ℝ) ≤ (N-t).factorial * leading q N t := by
  have hn : 0 < ((N-t).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hp
  calc
    _ = (q : ℝ)^1 := (pow_one _).symm
    _ ≤ (q : ℝ)^(N-2*t) := pow_le_pow_right₀ hq (by omega)
    _ ≤ (t.factorial : ℝ) * (q : ℝ)^(N-2*t) :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos t)
    _ = _ := by unfold leading; field_simp

theorem leading_comparison_proof (D : Design q N t K) (hh : 2*t < N) (hq : shift N ≤ q) :
    0 < leading q N t ∧ 0 < N.choose t ∧
    |(K : ℝ) / leading q N t - 1| ≤ errorConstant N t / q ∧
    |(rounded D : ℝ) / (leading q N t / N.choose t) - 1| ≤
      (errorConstant N t + N.choose t * ((N-t).factorial : ℝ)) / q := by
  have hpos : 0 < q := by have := D.loss; have := D.modes; omega
  have hL : 0 < leading q N t := by
    unfold leading
    have := Nat.factorial_pos t
    have := Nat.factorial_pos (N-t)
    positivity
  have hc := Nat.choose_pos (show t ≤ N by omega)
  have heq := (dimension D).2.2
  have hgap : q-q < modulus N := by rw [Nat.sub_self]; exact (nearby N q D.modes).1
  obtain ⟨lo, hi⟩ := power_bounds D.loss hh D.modes le_rfl hgap .fermion
    heq.ge heq.le
  have hx := squeeze hq hpos lo hi
  obtain ⟨_,_,h₀,h₁,_⟩ := ceiling_proof D
  refine ⟨hL,hc,hx,?_⟩
  exact round_estimate (by exact_mod_cast hpos) hL (by exact_mod_cast hc)
    (minimum_leading hpos hh) (by exact_mod_cast h₀) (by exact_mod_cast h₁) hx

end ParticleLoss.Comparison
