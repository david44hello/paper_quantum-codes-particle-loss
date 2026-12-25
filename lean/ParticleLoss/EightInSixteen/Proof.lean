/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EightInSixteen.Model
public import ParticleLoss.SevenOrders.Statements
public import ParticleLoss.SortedDesign.Statements
import Mathlib.Tactic

/-! # Verification of the binary construction and reduction to seventeen embeddings -/
@[expose] public section
noncomputable section

namespace ParticleLoss.EightInSixteen
open ParticleLoss.Subsystem ParticleLoss.SortedDesign ParticleLoss.Families

set_option maxHeartbeats 10000000 in
theorem checked_proof : Good color := by
  unfold Good
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
theorem inside_proof : Augmented (Ten.classes small) ∧
    Within (Ten.classes small) (Ten.classes color) := by
  let points := Fin.castLEEmb (show 8 ≤ 16 by decide)
  let rows := Fin.castLEEmb (show 14 ≤ 50 by decide)
  have cells : ∀ i x, (Ten.cell small i x).map points =
      Ten.cell color (rows i) (points x) := by
    unfold points rows
    decide +kernel
  refine ⟨?_, points, rows, ?_⟩
  · apply Ten.certify <;> decide +kernel
  · rintro i _ ⟨x, rfl⟩
    exact ⟨points x, cells i x⟩

theorem extension_proof : Extension 8 16 :=
  ⟨_, _, _, _, inside_proof.1, SortedDesign.sorted color checked_proof, inside_proof.2⟩

theorem sufficient_proof (h : SevenOrders.Seventeen) :
    AugmentedInput ∧ QuadrupleInput :=
  SevenOrders.sufficient extension_proof h

end ParticleLoss.EightInSixteen
