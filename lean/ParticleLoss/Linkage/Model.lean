/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Schur.Model
public import ParticleLoss.HardCore.Model

/-! # A dense unitary mode matrix and relabeling matrices -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Linkage
open Finset Matrix ParticleLoss.Raw ParticleLoss.Tensor ParticleLoss.Nested
open ParticleLoss.Schur ParticleLoss.Power ParticleLoss.SectorAction ParticleLoss.Covariance
open scoped ComplexOrder ComplexConjugate
variable {q n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {D : Modes q → Matrix I I ℂ}

/-- Identity on the orthogonal complement of the constant vector.
The constant vector acquires the phase I. -/
def mix (q : ℕ) : Modes q :=
  1 + Matrix.of fun _ _ => (Complex.I - 1) / (q : ℂ)

def perm (σ : Equiv.Perm (Fin q)) : Modes q :=
  Matrix.of fun i j => if j = σ i then 1 else 0

end ParticleLoss.Linkage
