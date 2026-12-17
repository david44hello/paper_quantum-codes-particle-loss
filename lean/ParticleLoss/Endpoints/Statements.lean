/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Endpoints.Estimate

/-! # The two endpoint expansions -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Endpoints
open Rates Progression
variable {q u N t : ℕ}

/-- A polynomial identity at every natural argument, including q < r. -/
theorem binomial (r : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree = r ∧ P.leadingCoeff = (r.factorial : ℝ)⁻¹ ∧
      ∀ q : ℕ, P.eval (q : ℝ) = (q.choose r : ℝ) := by
  exact binomial_proof r

/-- Leaving fewer than a period of modes vacant selects the largest
admissible integer, even when q itself is admissible. -/
theorem largest (hq : N ≤ q) :
    ∃ u, N ≤ u ∧ u ≤ q ∧ q-u < modulus N ∧ Nat.ModEq (modulus N) u N ∧
      ∀ v, v ≤ q → Nat.ModEq (modulus N) v N → v ≤ u := by
  exact largest_proof hq

/-- The same relative error bound holds for the sector ratio itself at
any nearby size, with its leading term still evaluated at q. -/
theorem ratio_error (ht : 1 ≤ t) (hh : 2*t < N) (hq : shift N ≤ q)
    (hu : N ≤ u) (huq : u ≤ q) (gap : q-u < modulus N) (kind : Kind) :
    0 < dim u t kind ∧ 0 < leading q N t ∧
      |ratio u N t kind / leading q N t - 1| ≤ errorConstant N t / q := by
  exact ratio_error_proof ht hh hq hu huq gap kind

/-- The lower ratio at the largest progression point and all three upper
ratios have matching leading term, with no existence input for this estimate. -/
theorem endpoints (ht : 1 ≤ t) (hh : 2*t < N) (hq : shift N ≤ q) :
    ∃ u, N ≤ u ∧ u ≤ q ∧ q-u < modulus N ∧ Nat.ModEq (modulus N) u N ∧
      (∀ v, v ≤ q → Nat.ModEq (modulus N) v N → v ≤ u) ∧
      0 < u.choose t ∧ 0 < leading q N t ∧
      |((u.choose (N-t) : ℝ) / u.choose t) / leading q N t - 1| ≤ errorConstant N t / q ∧
      ∀ kind, 0 < dim q t kind ∧
        |ratio q N t kind / leading q N t - 1| ≤ errorConstant N t / q := by
  exact endpoints_proof ht hh hq

end ParticleLoss.Endpoints
