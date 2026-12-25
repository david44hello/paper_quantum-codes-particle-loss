/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Tripling.Model
public import ParticleLoss.SlotCount.Model

/-! # Counting the three-group obligations -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FrameCount
open Finset ParticleLoss.StemGlue ParticleLoss.Tripling ParticleLoss.SlotCount
variable {V : Type} {n : ℕ}

def weight (v : ℕ) := v.choose 3 + 2*v.choose 2

abbrev Ground (n : ℕ) := Point (Position n)
abbrev Index (n : ℕ) := Rows Tripling.Group (Partial n) (FullRow n)

def active (a : Index n) : Finset (Ground n) :=
  (hole (piece (Position n)) a)ᶜ

def external (A : Finset (Ground n)) : Prop := ¬ Inside (piece (Position n)) A

end ParticleLoss.FrameCount
