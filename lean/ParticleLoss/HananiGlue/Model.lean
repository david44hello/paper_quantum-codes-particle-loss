/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.HananiFrame.Model
public import ParticleLoss.HananiLocal.Model

/-! # Filling missing groups in almost parallel rows -/

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiGlue
open Finset Hanani KirkmanGlue Starter GroupDesign HananiFrame HananiLocal
variable {X G I : Type} [Fintype X] [DecidableEq G]
variable {g : X → G} {F : Rows X} {A : G → Classes X}

def H (n : ℕ) : Prop := Present (6*n+1)

/-- Retain each partial row at its own ordinary label. Combine the
local residual classes at the one common label. -/
def combine (F : Rows X) (A : G → Classes X) : Classes X :=
  fun j B => (∃ a, A a j B) ∨ ∃ i, j = some i ∧ F i B

end ParticleLoss.HananiGlue
