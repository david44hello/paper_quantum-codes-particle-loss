/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Balance.Distributions

/-! # Finite balancing for the general cap-one guarantee -/

@[expose] public section
noncomputable section

namespace ParticleLoss.Balance
open Finset
variable {I L J E : Type} {K : ℕ}
variable [Fintype I] [Fintype L] [Fintype J] [Fintype E]

/-- There is a global minimum over colorings and probability weights. -/
theorem minimum [Nonempty I] [Nonempty L] (X : I → L → J → ℝ) :
    ∃ c w, Smallest X c w := by
  exact minimum_proof X

omit [Fintype L] in
/-- If a minimum is positive, a minimizing choice leaves an index unused. -/
theorem boundary (X : I → L → J → ℝ) (hd : Fintype.card J < Fintype.card I)
    (c : I → L) (w : I → ℝ) (h : Smallest X c w) (hp : 0 < cost (mix (chosen X c) w)) :
    ∃ u, Smallest X c u ∧ ∃ i, u i = 0 := by
  exact boundary_proof X hd c w h hp

/-- The zero-sum case of the colorful convex hull theorem. -/
theorem colorful [Nonempty L] (X : I → L → J → ℝ)
    (hd : Fintype.card J < Fintype.card I) (hz : ∀ i, ∑ k, X i k = 0) :
    ∃ c w, Probability w ∧ mix (chosen X c) w = 0 := by
  exact colorful_proof X hd hz

/-- K disjoint distributions with identical loss means at the sharp count
threshold, including K=1 and allowing vanishing label probabilities. -/
theorem distributions (p : I → E → ℝ) (hp : ∀ i, Probability (p i)) (hk : 0 < K)
    (hd : (K-1) * Fintype.card E < Fintype.card I) :
    ∃ μ : Fin K → I → ℝ, Balanced p μ := by
  exact distributions_proof p hp hk hd

end ParticleLoss.Balance
