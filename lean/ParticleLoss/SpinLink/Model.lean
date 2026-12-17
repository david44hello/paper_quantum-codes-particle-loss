/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinProjector.Model
public import ParticleLoss.DecoderChange.Model
public import ParticleLoss.Spin.Model

/-! # Two-mode spin and physical encoders -/
@[expose] public section
noncomputable section

namespace ParticleLoss.SpinLink
open Finset Matrix ParticleLoss.Binary ParticleLoss.Boson
open ParticleLoss.SpinProjector ParticleLoss.DecoderChange
open scoped ComplexConjugate
variable {n N K j : ℕ}

/-- The zero-mean condition on every unit vector in the image. -/
def zeroSpin (W : Fin K → H N) : Prop :=
  ∀ v : Fin K → ℂ, star (encode W v) ⬝ᵥ encode W v = 1 →
    Spin.ZeroMean N (rawWord (encode W v))

/-- The physical one-body marginal on every unit vector in the image. -/
def halfSpin (W : Fin K → H N) : Prop :=
  ∀ v : Fin K → ℂ, star (encode W v) ⬝ᵥ encode W v = 1 →
    SpinProjector.marginal 1 (encode W v) = (1/2 : ℂ) • (1 : Op 1)

end ParticleLoss.SpinLink
