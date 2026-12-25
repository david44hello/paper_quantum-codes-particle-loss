/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EightInSixteen.Proof

@[expose] public section
noncomputable section

namespace ParticleLoss.EightInSixteen
open ParticleLoss.Subsystem ParticleLoss.SortedDesign ParticleLoss.Families

theorem checked : Good color := by
  exact checked_proof

theorem inside : Augmented (Ten.classes small) ∧
    Within (Ten.classes small) (Ten.classes color) := by
  exact inside_proof

theorem extension : Extension 8 16 := by
  exact extension_proof

/-- The seventeen remaining embeddings suffice for both design inputs. -/
theorem sufficient (h : SevenOrders.Seventeen) :
    AugmentedInput ∧ QuadrupleInput := by
  exact sufficient_proof h

end ParticleLoss.EightInSixteen
