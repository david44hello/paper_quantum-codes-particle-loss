/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Power.Model

/-! # Restriction of identical mode changes to particle sectors -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SectorAction
open Finset Matrix ParticleLoss.Raw ParticleLoss.Tensor ParticleLoss.Covariance
open ParticleLoss.Nested ParticleLoss.Power
open scoped ComplexConjugate ComplexOrder
variable {q n N t : ℕ} {X : Modes q}

def sym (X : Modes q) (n : ℕ) :=
  sector (symmetric (q := q) (N := n)) n X

def extPower (X : Modes q) (n : ℕ) :=
  sector (squareFree (q := q) (N := n) true) n X

def transform (X : Modes q) (v : StringOf q → ℂ) (Y : Tuple q n) :=
  (tensor X n *ᵥ (fun Z => v (List.ofFn Z))) Y

end ParticleLoss.SectorAction
