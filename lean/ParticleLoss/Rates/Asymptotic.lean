/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Rates.Maximum
public import ParticleLoss.Rates.Powers
public import ParticleLoss.Rates.Error
import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ParticleLoss.Rates
open Finset Nested Progression
open scoped ComplexConjugate

variable {q u m N t K : ℕ}

theorem error_at_proof (ht : 1 ≤ t) (hh : 2*t < N) (hq : shift N ≤ q)
    (hu : N ≤ u) (huq : u ≤ q) (gap : q-u < modulus N) (P : Resolution u N)
    (kind : Kind) :
    ∃ K, optimum q N t kind K ∧ 0 < K ∧ 0 < leading q N t ∧
      |(K : ℝ) / leading q N t - 1| ≤ errorConstant N t / q := by
  obtain ⟨K,hm,hp,_,_,hlo,hhi⟩ := bounds_at_proof ht hh hu huq P kind
  obtain ⟨lo,hi⟩ := power_bounds_proof ht hh hu huq gap kind hlo hhi
  have hpos : 0 < q := by omega
  refine ⟨K,hm,hp,?_,squeeze hq hpos lo hi⟩
  unfold leading
  have ht' := Nat.factorial_pos t
  have hn := Nat.factorial_pos (N-t)
  positivity

theorem all_integers_proof (ht : 1 ≤ t) (hh : 2*t < N) (hres : CompleteResolutionInput N) :
    0 < errorConstant N t ∧ ∃ q₀ : ℕ, ∀ q : ℕ, q₀ < q → ∀ kind : Kind,
      ∃ K, optimum q N t kind K ∧ 0 < K ∧ 0 < leading q N t ∧
        |(K : ℝ) / leading q N t - 1| ≤ errorConstant N t / q := by
  have hpos : 0 < modulus N := (nearby N N le_rfl).1
  constructor
  · unfold errorConstant shift
    have : 0 < N-2*t := by omega
    positivity
  obtain ⟨q₀,h⟩ := hres
  refine ⟨q₀ + shift N, ?_⟩
  intro q hq kind
  have hqN : N ≤ q := by unfold shift at hq; omega
  obtain ⟨_,u,hu,huq,gap,hmod⟩ := nearby N q hqN
  have hu₀ : q₀ < u := by unfold shift at hq; omega
  obtain ⟨P⟩ := h u hu₀ hmod
  exact error_at_proof ht hh (by omega) hu huq gap P kind

end ParticleLoss.Rates
