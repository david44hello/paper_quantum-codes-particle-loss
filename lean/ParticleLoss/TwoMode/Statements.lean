/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.TwoMode.Independent
public import ParticleLoss.TwoMode.Examples
import Mathlib.Tactic

/-!
# Exact attainment for one loss in two modes

The dimension bound is `one_loss_bound`. Here `Perfect` means equality
before rounding. The obstruction already holds for the Gram equations,
and the three witnesses have explicit trace-preserving decoders.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.TwoMode
variable {N K : ℕ} {C : Encoder K} {G : Gram}

theorem perfect_flat_bound (hN : 2 ≤ N) (eq : 2*K = N)
    (orth : Orthonormal N C) (h : Flat N C G) : N ≤ 6 := by
  obtain _ | _ | n := N
  · omega
  · omega
  by_cases large : 3 ≤ n+2
  · obtain ⟨r, hr, f, hf⟩ := perfect_windows large eq orth h
    have := windows_bound hr hf
    omega
  · omega

theorem perfect_iff (hN : 2 ≤ N) : Perfect N ↔ N = 2 ∨ N = 4 ∨ N = 6 := by
  constructor
  · rintro ⟨K,eq,C,hC⟩
    obtain ⟨G,h⟩ := recovery_flat hN hC
    have := perfect_flat_bound hN eq hC.1 h
    omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨1,rfl,codeTwo,examples.1⟩
    · exact ⟨2,rfl,codeFour,examples.2.1⟩
    · exact ⟨3,rfl,codeSix,examples.2.2⟩

end ParticleLoss.TwoMode
