/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Power.Model

/-! # The two reduced states over the full loss range -/
@[expose] public section
noncomputable section

namespace ParticleLoss.AllLosses
open Finset Matrix ParticleLoss.Bound ParticleLoss.Entropy ParticleLoss.Input
open ParticleLoss.Covariance ParticleLoss.Power ParticleLoss.Raw ParticleLoss.Tensor
open scoped ComplexOrder ComplexConjugate
variable {I A E : Type} [Fintype I] [Fintype A] [Fintype E]
variable [DecidableEq I] [DecidableEq A] [DecidableEq E]
variable {V : Split I A E} {q N m t : ℕ} {X : Modes q}

/-- Both partial traces are positive with trace one. -/
def Both (V : Split I A E) (M : Matrix I I ℂ) : Prop :=
  Density (send (keep V) M) ∧ Density (send (lose V) M)

/-- The two marginal entropies and their difference are unchanged. -/
def Unchanged (V : Split I A E) (U M : Matrix I I ℂ) : Prop :=
  entropy (send (keep V) (act U M)) = entropy (send (keep V) M) ∧
  entropy (send (lose V) (act U M)) = entropy (send (lose V) M) ∧
  info V (act U M) = info V M

end ParticleLoss.AllLosses
