/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.SpinExamples.Proof

@[expose] public section
noncomputable section

namespace ParticleLoss.SpinExamples
open ParticleLoss.TwoMode

theorem two_particles : amplitudes 2 (codeTwo 0) = (fun i => if i = 1 then 1 else 0) := by
  exact two_particles_proof

theorem four_particles (k : Fin 2) : amplitudes 4 (codeFour k) = four k := by
  exact four_particles_proof k

theorem central : amplitudes 6 (codeSix 0) = (fun i => if i = 3 then 1 else 0) := by
  exact central_proof

theorem okada_pair : amplitudes 6 (codeSix 1) = okadaWord 1 ∧
    amplitudes 6 (codeSix 2) = okadaWord 0 := by
  exact okada_pair_proof

theorem okada_span :
    Submodule.span ℂ {amplitudes 6 (codeSix 1), amplitudes 6 (codeSix 2)} =
      Submodule.span ℂ (Set.range okadaWord) := by
  exact okada_span_proof

theorem spin_basis : amplitudes 6 (codeSix 0) = spinWord 2 ∧
    amplitudes 6 (codeSix 1) = spinWord 0 ∧ amplitudes 6 (codeSix 2) = -spinWord 1 := by
  exact spin_basis_proof

end ParticleLoss.SpinExamples
