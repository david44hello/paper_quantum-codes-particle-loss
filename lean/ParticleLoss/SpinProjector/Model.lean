/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinKernel.Model

/-! # Physical projectors and reduced density matrices -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinProjector
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson ParticleLoss.Power
open ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Rotation ParticleLoss.SpinTrace
open ParticleLoss.SpinKernel
open scoped ComplexConjugate
variable {n N K M r : ℕ}

/-- The sum of the rank-one matrices of the codewords. -/
def projector (W : Fin K → H N) : Op N := ∑ k, vecMulVec (W k) (star (W k))

def centered (W : Fin K → H N) : Op N :=
  projector W - ((K:ℂ)/(N+1)) • (1 : Op N)

/-- Keep the first r particles in the occupation basis, tracing over M-r. -/
def marginal (r : ℕ) (x : H M) : Op r :=
  let B : Matrix (Occ 2 r) (Occ 2 (M-r)) ℂ :=
    Matrix.of fun Y Z => (cut 2 M (M-r) r Y *ᵥ x) Z
  B * Bᴴ

end ParticleLoss.SpinProjector
