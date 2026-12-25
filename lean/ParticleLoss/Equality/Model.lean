/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Boson.Model

/-! # One-mode annihilation in occupation coordinates -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Equality
open Finset Matrix ParticleLoss.Bound ParticleLoss.Boson
open scoped ComplexConjugate
variable {q N K : ℕ}

def mode (i : Fin q) : Occ q 1 := Sym.mk {i} (by simp)

/-- Unnormalized annihilation in a named mode, retaining all survivor labels. -/
def annihilate (v : Occ q N → ℂ) (i : Fin q) (Y : Occ q (N-1)) : ℂ :=
  (Real.sqrt (N:ℝ) : ℂ) * splitLoss q N 1 v Y (mode i)

/-- The whole orthonormal basis uses a single mode labelling. -/
def Nonnegative (W : Fin K → Occ q N → ℂ) : Prop :=
  ∀ k B, ∃ x : ℝ, 0 ≤ x ∧ W k B = (x : ℂ)

end ParticleLoss.Equality
