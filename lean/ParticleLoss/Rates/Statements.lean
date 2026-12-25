/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Rates.Asymptotic

@[expose] public section
noncomputable section

namespace ParticleLoss.Rates
open Finset Nested Progression
open scoped ComplexConjugate

variable {q u m N t K : ℕ}

/-- The lower occupation ratio and upper sector ratio in the proof
of Theorem 1. Both denominators are positive. -/
theorem bounds_at (ht : 1 ≤ t) (hh : 2*t < N) (hu : N ≤ u) (huq : u ≤ q)
    (P : Resolution u N) (kind : Kind) :
    ∃ K, optimum q N t kind K ∧ 0 < K ∧ 0 < u.choose t ∧ 0 < dim q t kind ∧
      u.choose (N-t) ≤ K * u.choose t ∧ K * dim q t kind ≤ dim q (N-t) kind := by
  exact bounds_at_proof ht hh hu huq P kind

/-- Fixed shifts suffice for every sector when the unused mode count is
less than one period. -/
theorem power_bounds (ht : 1 ≤ t) (hh : 2*t < N) (hu : N ≤ u) (huq : u ≤ q)
    (gap : q-u < modulus N) (kind : Kind)
    (lo : u.choose (N-t) ≤ K * u.choose t) (hi : K * dim q t kind ≤ dim q (N-t) kind) :
    t.factorial * (q-shift N)^(N-2*t) ≤ (N-t).factorial * K ∧
    (N-t).factorial * K ≤ t.factorial * (q+shift N)^(N-2*t) := by
  exact power_bounds_proof ht hh hu huq gap kind lo hi

/-- Relative error at any mode count admitting a nearby resolution. -/
theorem error_at (ht : 1 ≤ t) (hh : 2*t < N) (hq : shift N ≤ q)
    (hu : N ≤ u) (huq : u ≤ q) (gap : q-u < modulus N) (P : Resolution u N)
    (kind : Kind) :
    ∃ K, optimum q N t kind K ∧ 0 < K ∧ 0 < leading q N t ∧
      |(K : ℝ) / leading q N t - 1| ≤ errorConstant N t / q := by
  exact error_at_proof ht hh hq hu huq gap P kind

/-- Theorem 1, equation (2). Given the explicit complete resolution
input, all sufficiently large integers qualify, with a single rate for
fermions, hard-core bosons and unrestricted bosons. -/
theorem all_integers (ht : 1 ≤ t) (hh : 2*t < N) (hres : CompleteResolutionInput N) :
    0 < errorConstant N t ∧ ∃ q₀ : ℕ, ∀ q : ℕ, q₀ < q → ∀ kind : Kind,
      ∃ K, optimum q N t kind K ∧ 0 < K ∧ 0 < leading q N t ∧
        |(K : ℝ) / leading q N t - 1| ≤ errorConstant N t / q := by
  exact all_integers_proof ht hh hres

end ParticleLoss.Rates
