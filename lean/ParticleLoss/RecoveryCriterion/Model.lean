/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Polarization.Model

@[expose] public section
noncomputable section

namespace ParticleLoss.RecoveryCriterion
open Finset Matrix ParticleLoss.Bound
open scoped ComplexConjugate

variable {q N t K : ℕ} {I A E : Type} [Fintype I] [Fintype A] [Fintype E]
variable [DecidableEq A] [DecidableEq E]

/-- One matrix per logical label. The row index is the recovery
outcome. Its entries act on the original survivor coordinates. -/
def operators (X : Fin K → Matrix A E ℂ) (H : Matrix E E ℂ) (j k : Fin K) :
    Matrix A A ℂ := X j * H * (X k)ᴴ

def projectionSum (R : Fin K → Matrix A A ℂ) : Matrix A A ℂ :=
  ∑ k, (R k)ᴴ * R k

def complete (R : Fin K → Matrix A A ℂ) (j : Fin K) : Recovery K A (A ⊕ A) :=
  fun s k a => match s with
  | .inl b => R k b a
  | .inr b => if k = j then (1 - projectionSum R) b a else 0

end ParticleLoss.RecoveryCriterion
