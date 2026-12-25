/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.EightInTwentyTwo.Model
public import ParticleLoss.StemChain.Statements
import Mathlib.Tactic

/-! # The complete embedding and the resulting code families -/
@[expose] public section
noncomputable section

namespace ParticleLoss.EightInTwentyTwo
open Finset ParticleLoss.Families ParticleLoss.Subsystem ParticleLoss.SortedDesign
open ParticleLoss.TriplingSeries

set_option maxHeartbeats 10000000 in
/-- Cell sizes and sorted pair and triple checks on the larger table. -/
theorem checked : Good color := by
  unfold Good
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 4000000 in
/-- The small resolution embeds on the specified rows of the very same table. -/
theorem inside : Augmented (Ten.classes small) ∧
    Within (Ten.classes small) (Ten.classes color) := by
  let e := Fin.castLEEmb (show 8 ≤ 22 by decide)
  let f := Fin.castLEEmb (show 14 ≤ 91 by decide)
  have cells : ∀ i x, (Ten.cell small i x).map e = Ten.cell color (f i) (e x) := by
    unfold e f
    decide +kernel
  refine ⟨?_,e,f,?_⟩
  · apply Ten.certify <;> decide +kernel
  · rintro i _ ⟨x,rfl⟩
    exact ⟨e x,cells i x⟩

/-- An actual embedded pair of augmented resolutions. -/
theorem extension : Extension 8 22 := by
  exact ⟨_,_,_,_,inside.1,SortedDesign.sorted color checked,inside.2⟩

/-- Unrestricted optimal codes and decoders at 14·2^j−6 and all doublings.
The ordinary and both square-free results start at positive doublings. -/
theorem family (j : ℕ) : Family (14*2^j-6) := by
  exact StemChain.families (s := 8) (by decide) (by decide) 0 extension j

/-- Three additional mode counts with their optimal unrestricted dimensions. -/
theorem examples : Optimal 50 4 442 ∧ Optimal 106 4 1926 ∧ Optimal 218 4 8030 := by
  exact ⟨((family 2).1 0).2.1,((family 3).1 0).2.1,((family 4).1 0).2.1⟩

end ParticleLoss.EightInTwentyTwo
