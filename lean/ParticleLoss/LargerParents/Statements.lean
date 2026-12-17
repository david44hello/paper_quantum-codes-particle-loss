/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.LargerParents.Proof

/-! # A finite reduction using orders eighty-two and ninety-four -/
@[expose] public section
noncomputable section

namespace ParticleLoss.LargerParents
open ParticleLoss.Subsystem ParticleLoss.Families ParticleLoss.FourDesigns

/-- The finite implication uses only growth and composition. -/
theorem checked : ThirteenInputs.check targets start certificate = true := by
  exact checked_proof

/-- Every eligible order from 34 outside the ten exceptions has the three embeddings. -/
theorem propagate (h : ThirteenInputs.Holds requests) (v : ℕ) (hv : 34 ≤ v)
    (hr : FiniteStart.Needed v) (he : v ∉ exceptions) : SevenOrders.Three v := by
  exact propagate_proof h v hv hr he

/-- The ten-point embedding holds even at each exceptional order. -/
theorem ten (h : ThirteenInputs.Holds requests) (v : ℕ) (hv : 34 ≤ v)
    (hr : FiniteStart.Needed v) : Extension 10 v := by
  exact ten_proof h v hv hr

/-- Eleven separate embeddings imply the general augmented and ordinary inputs. -/
theorem sufficient (h : ThirteenInputs.Holds requests) : AugmentedInput ∧ QuadrupleInput := by
  exact sufficient_proof h

end ParticleLoss.LargerParents
