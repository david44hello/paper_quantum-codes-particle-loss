/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Progression.Exact

@[expose] public section
noncomputable section

namespace ParticleLoss.Progression
open Finset Nested
open scoped ComplexConjugate

variable {q n m r N t K : ℕ}

/-- The common modulus and a nearby admissible mode count. -/
theorem nearby (N q : ℕ) (hq : N ≤ q) :
    0 < modulus N ∧ ∃ u, N ≤ u ∧ u ≤ q ∧ q-u < modulus N ∧ Nat.ModEq (modulus N) u N := by
  exact nearby_proof N q hq

/-- A complete resolution at q=N is witnessed by the sole block. -/
theorem full_resolution (N : ℕ) : Nonempty (Resolution N N) := by
  exact full_resolution_proof N

/-- Extracting the two strengths is a deduction from the hierarchy,
with no external assumption. -/
theorem extract_design (hq : N ≤ q) (ht : 1 ≤ t) (hh : 2*t < N)
    (P : Resolution q N) : ∃ K, Nonempty (Design q N t K) := by
  exact extract_design_proof hq ht hh P

/-- Exact ratio and uniform marginal given a complete resolution. -/
theorem exact_of_resolution (hq : N ≤ q) (ht : 1 ≤ t) (hh : 2*t < N)
    (P : Resolution q N) :
    ∃ K, 0 < K ∧ 0 < q.choose t ∧ K * q.choose t = q.choose (N-t) ∧
      (∀ fermion, Maximum q N t fermion K) ∧
      ∃ W : Fin K → Sector q N → ℂ, Corrects (splitLoss q N t true) W ∧
        ∀ x : Fin K → ℂ, (∑ k, x k * conj (x k)) = 1 →
        ∀ T S : Sector q t, let v := splitLoss q N t true (encode W x)
        marginal v v T S = if T = S then (q.choose t : ℂ)⁻¹ else 0 := by
  exact exact_of_resolution_proof hq ht hh P

/-- Theorem 1, exact part, and attainment in Corollary 5.
The only design existence input is Keevash's Theorem 1.3. -/
theorem progression (ht : 1 ≤ t) (hh : 2*t < N) (hres : CompleteResolutionInput N) :
    ∃ q₀, ∀ q : ℕ, q₀ < q → Nat.ModEq (modulus N) q N →
    ∃ K, 0 < K ∧ 0 < q.choose t ∧ K * q.choose t = q.choose (N-t) ∧
      (∀ fermion, Maximum q N t fermion K) ∧
      ∃ W : Fin K → Sector q N → ℂ, Corrects (splitLoss q N t true) W ∧
        ∀ x : Fin K → ℂ, (∑ k, x k * conj (x k)) = 1 →
        ∀ T S : Sector q t, let v := splitLoss q N t true (encode W x)
        marginal v v T S = if T = S then (q.choose t : ℂ)⁻¹ else 0 := by
  exact progression_proof ht hh hres

end ParticleLoss.Progression
