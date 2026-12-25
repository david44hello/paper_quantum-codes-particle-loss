/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.DoubleDesign.Model
public import ParticleLoss.Affine.Model

/-! # Ordinary and augmented resolutions for four particles -/
@[expose] public section
noncomputable section

namespace ParticleLoss.FourDesigns
open Finset ParticleLoss.Families
variable {q : ℕ}

def Ordinary (q : ℕ) : Prop :=
  ∃ m, ∃ D : Blocks q m, Uniform D 4 3 ∧ Full D

def Aug (q : ℕ) : Prop :=
  ∃ m, ∃ D : Blocks q m, Augmented D

def AllCodes (q : ℕ) : Prop :=
  Optimal q 4 ((q+1)*(q+2)/6) ∧
  ∃ D : Blocks q (q.choose 3/q), Uniform D 4 3 ∧ Full D ∧ Affine.Realized 4 D

end ParticleLoss.FourDesigns
