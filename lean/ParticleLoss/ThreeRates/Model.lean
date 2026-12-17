/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Rates.Model
public import ParticleLoss.KirkmanOrders.Model

/-! # Exact optima and all-integer bounds from two design levels -/

@[expose] public section
noncomputable section

namespace ParticleLoss.ThreeRates
open Finset Nested Progression Rates
open scoped ComplexConjugate
variable {q u N t K : ℕ}

/-- The attaining subspace and both square-free maxima at a single order. -/
def ExactAt (q N t K : ℕ) : Prop :=
  0 < K ∧ 0 < q.choose t ∧ K * q.choose t = q.choose (N-t) ∧
    (∀ fermion, Maximum q N t fermion K) ∧
    ∃ W : Fin K → Sector q N → ℂ, Corrects (splitLoss q N t true) W ∧
      ∀ x : Fin K → ℂ, (∑ k, x k * conj (x k)) = 1 →
      ∀ T S : Sector q t, let v := splitLoss q N t true (encode W x)
      marginal v v T S = if T = S then (q.choose t : ℂ)⁻¹ else 0

end ParticleLoss.ThreeRates
