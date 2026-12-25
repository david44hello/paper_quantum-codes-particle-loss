/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Subsystem.Model
public import ParticleLoss.LocalTen.Model

/-! # Replacing an embedded augmented resolution -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Replacement
open Finset ParticleLoss.Relabel ParticleLoss.Families ParticleLoss.LocalTen
open ParticleLoss.Subsystem
variable {V W I J : Type}

/-- Remove exactly the old image and put the new table into the same
point and label positions. -/
def swapIn (e : V ↪ W) (f : I ↪ J) (C A : Table V I) (D : Table W J) : Table W J :=
  fun j B => (D j B ∧ ¬ push e f C j B) ∨ push e f A j B

end ParticleLoss.Replacement
