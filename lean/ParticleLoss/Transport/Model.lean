/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Entropy.Model

/-! # Classical weights of a channel in two spectral bases -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Transport
open Finset Matrix ParticleLoss.Bound ParticleLoss.Spectral ParticleLoss.Entropy
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} {K : ℕ}
variable [Fintype A] [Fintype E] [Fintype J] [DecidableEq A] [DecidableEq E]
variable {V : Split I A E} {R : J → Matrix E A ℂ} {d : ℝ}

/-- Matrix entries between two unitary bases. -/
def inBases (U : Matrix A A ℂ) (V : Matrix E E ℂ) (X : Matrix E A ℂ) :=
  Vᴴ * X * U

def weights (R : J → Matrix E A ℂ) (U : Matrix A A ℂ) (V : Matrix E E ℂ)
    (j : E) (i : A) : ℝ :=
  ∑ k, Complex.normSq (inBases U V (R k) j i)

/-- The three finite sum identities for the transition weights. -/
structure Moves (w : E → A → ℝ) (d : ℝ) (a : A → ℝ) (b : E → ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ w j i
  columns : ∀ i, ∑ j, w j i = 1
  rows : ∀ j, ∑ i, w j i = d
  send : ∀ j, ∑ i, w j i * a i = b j

/-- Relative entropy of a density matrix with respect to its uniform state. -/
def toUniform (M : Matrix A A ℂ) : ℝ :=
  Real.log (Fintype.card A) - entropy M

end ParticleLoss.Transport
