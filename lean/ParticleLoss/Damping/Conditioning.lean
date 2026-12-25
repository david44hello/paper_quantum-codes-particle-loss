/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Damping.Entries
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Damping
open Finset Nested
open scoped ComplexConjugate
variable {q N t : ℕ} {I A E : Type} {γ : ℝ}

theorem branch_factor (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (N t : ℕ) :
    let c := (Real.sqrt γ : ℂ)^t * (Real.sqrt (1-γ) : ℂ)^(N-t) *
      (Real.sqrt (N.choose t : ℝ) : ℂ)
    c * conj c = (probability γ N t : ℂ) := by
  dsimp only
  simp only [map_mul, map_pow, Complex.conj_ofReal]
  rw [← sq, mul_pow, mul_pow, pow_right_comm _ t 2, pow_right_comm _ (N-t) 2]
  simp only [← Complex.ofReal_pow, Real.sq_sqrt h₀, Real.sq_sqrt (sub_nonneg.mpr h₁),
    Real.sq_sqrt (Nat.cast_nonneg (N.choose t)), probability, Complex.ofReal_mul]
  ring

theorem decay_proof (ht : t ≤ N) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (v w : Sector q N → ℂ)
    (Y Z : Sector q (N-t)) :
    decayBlock γ t v w Y.val Z.val =
      (probability γ N t : ℂ) * traceLost (splitLoss q N t false) v w Y Z := by
  unfold decayBlock traceLost
  rw [mul_sum]
  apply sum_congr rfl
  intro T _
  rw [amplitude_proof ht, amplitude_proof ht, map_mul, mul_mul_mul_comm,
    branch_factor h₀ h₁ N t]

theorem decay_trace_proof (ht : t ≤ N) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (v : Sector q N → ℂ)
    (hv : ∑ B, v B * conj (v B) = 1) :
    (∑ Y : Sector q (N-t), decayBlock γ t v v Y.val Y.val) = (probability γ N t : ℂ) := by
  simp_rw [decay_proof ht h₀ h₁, traceLost]
  rw [← mul_sum, SquareFree.normalized_split ht false v, hv, mul_one]

/-- Conditioning is only defined for positive count probability. -/
theorem conditional_proof (ht : t ≤ N) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hp : 0 < probability γ N t) (v w : Sector q N → ℂ) (Y Z : Sector q (N-t)) :
    decayBlock γ t v w Y.val Z.val / (probability γ N t : ℂ) =
      traceLost (splitLoss q N t false) v w Y Z := by
  rw [decay_proof ht h₀ h₁, mul_comm, mul_div_cancel_right₀]
  exact_mod_cast hp.ne'

end ParticleLoss.Damping
