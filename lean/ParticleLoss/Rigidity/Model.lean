/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Occupation.Model
public import ParticleLoss.Okada.Model

/-! # The spectral equality case for one lost particle -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Rigidity
open Finset Matrix ParticleLoss.Boson ParticleLoss.Bound ParticleLoss.Spectral
open ParticleLoss.Number ParticleLoss.Occupation ParticleLoss.Okada
open scoped ComplexConjugate ComplexOrder
variable {q n N K : ℕ}

/-- Single-mode orthonormality in occupation coordinates. -/
def OrthoModes (b : Module.Basis (Fin q) ℂ (Sector q 1)) : Prop :=
  ∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0

/-- The full eigenbasis together with the marked modes at eigenvalue r. -/
def Diagonalizes (M : Matrix (Occ q 1) (Occ q 1) ℂ) (r : ℝ)
    (b : Module.Basis (Fin q) ℂ (Sector q 1)) (S : Finset (Fin q)) : Prop :=
  OrthoModes b ∧ (∀ i, ∃ t : ℝ, M *ᵥ b i = (t : ℂ) • b i) ∧
    (∀ i, i ∈ S ↔ M *ᵥ b i = (r : ℂ) • b i) ∧ S.card = mult M r

end ParticleLoss.Rigidity
