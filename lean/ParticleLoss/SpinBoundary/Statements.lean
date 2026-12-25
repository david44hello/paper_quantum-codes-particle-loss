/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinBoundary.Proof

@[expose] public section
noncomputable section

namespace ParticleLoss.SpinBoundary
open ParticleLoss.Binary ParticleLoss.SpinLink
variable {N K : ℕ}

/-- Polarized loss images fit in the N-dimensional output even at N = 1. -/
theorem count (hn : 1 ≤ N) (W : Fin K → H N) (ho : Orth W) (hs : zeroSpin W) :
    2*K ≤ N ∧ K ≤ N/2 := by
  exact count_proof hn W ho hs

/-- Exact equality with half an odd particle count is impossible before rounding. -/
theorem odd (hn : Odd N) (K : ℕ) : 2*K ≠ N := by
  exact odd_proof hn K

end ParticleLoss.SpinBoundary
