/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Haar.Model

/-! # Orbit of a density matrix under compatible mode actions -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HaarBound
open Finset Matrix MeasureTheory ParticleLoss.Bound ParticleLoss.Entropy
open ParticleLoss.Power ParticleLoss.SectorAction ParticleLoss.Covariance ParticleLoss.Input
open ParticleLoss.Haar
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
variable {q N t K : ℕ} {A E I J : Type}
variable [Fintype I] [Fintype A] [Fintype E] [Fintype J]
variable [DecidableEq I] [DecidableEq A] [DecidableEq E]
variable {V : Split I A E} {R : J → Matrix E A ℂ} {d : ℝ}

/-- The input, survivor, and environment carry compatible continuous actions
of the same group. -/
structure Triple (V : Split I A E) (U : Modes q → Matrix I I ℂ)
    (P : Modes q → Matrix A A ℂ) (Q : Modes q → Matrix E E ℂ) : Prop where
  input : Action U
  left : Action P
  right : Action Q
  split : ∀ X : UG q, Respects V (U X.val) (P X.val) (Q X.val)

end ParticleLoss.HaarBound
