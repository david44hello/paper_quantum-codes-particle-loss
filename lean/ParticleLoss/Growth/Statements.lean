/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Growth.Proof

@[expose] public section
noncomputable section

namespace ParticleLoss.Growth
open Finset Nested Rates
variable {q N t : ℕ}

theorem dimensions (q m : ℕ) :
    Fintype.card (Sector q m) = q.choose m ∧
    Fintype.card (Boson.Occ q m) = (q+m-1).choose m := by
  exact dimensions_proof q m

theorem covering (q N t : ℕ) :
    ∃ F : Finset (Sector q N), Separated.Packing F t ∧ Covers F t := by
  exact covering_proof q N t

theorem count (hq : N ≤ q) (ht : t ≤ N)
    {F : Finset (Sector q N)} (hc : Covers F t) :
    q.choose (N-t) ≤ F.card * (N.choose t)^2 := by
  exact count_proof hq ht hc

theorem simultaneous (hq : N ≤ q) (ht : t ≤ N) :
    ∃ K : ℕ, 0 < K ∧ q.choose (N-t) ≤ (N.choose t)^2 * K * q.choose t ∧
      ∀ kind : Kind, realizable q N t kind K := by
  exact simultaneous_proof hq ht

theorem bounds (hq : N ≤ q) (ht : 1 ≤ t) (hh : 2*t < N) (kind : Kind) :
    ∃ K : ℕ, optimum q N t kind K ∧ 0 < K ∧
      q.choose (N-t) ≤ (N.choose t)^2 * K * q.choose t ∧
      K * dim q t kind ≤ dim q (N-t) kind := by
  exact bounds_proof hq ht hh kind

theorem powers (hq : N ≤ q) (ht : 1 ≤ t) (hh : 2*t < N) (kind : Kind) :
    ∃ K : ℕ, optimum q N t kind K ∧ 0 < K ∧
      t.factorial * (q+t-N)^(N-2*t) ≤ (N-t).factorial * (N.choose t)^2 * K ∧
      (N-t).factorial * K ≤ t.factorial * (q+shift N)^(N-2*t) := by
  exact powers_proof hq ht hh kind

theorem unbounded (ht : 1 ≤ t) (hh : 2*t < N) (L : ℕ) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ kind : Kind, ∃ K, optimum q N t kind K ∧ L ≤ K := by
  exact unbounded_proof ht hh L

end ParticleLoss.Growth
