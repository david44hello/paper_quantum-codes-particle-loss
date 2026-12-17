/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Resolvent.Model

/-! # Variational expression for an entropy difference -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Variational
open Finset Matrix MeasureTheory ParticleLoss.Bound ParticleLoss.Entropy
open ParticleLoss.Transport ParticleLoss.Resolvent
open scoped ComplexOrder ComplexConjugate
variable {A E I J : Type} [Fintype A] [Fintype E] [Fintype J]
variable [DecidableEq A] [DecidableEq E]
variable {V : Split I A E} {R : J → Matrix E A ℂ} {d : ℝ}

/-- The real part of the Hilbert–Schmidt pairing. -/
def pair (X Y : Matrix E A ℂ) : ℝ := (trace (Xᴴ * Y)).re

def score (s : ℝ) (M : Matrix A A ℂ) (B : Matrix E E ℂ) (Z X : Matrix E A ℂ) : ℝ :=
  (1-s) * (2 * pair X (Z * M - B * Z) - s * pair X (X * M) - (1-s) * pair X (B * X))

/-- The trial family X is fixed while M varies. -/
def trial (R X : J → Matrix E A ℂ) (s : ℝ) (M : Matrix A A ℂ) :=
  ∑ k, score s M (send R M) (R k) (X k)

/-- Integral density for the entropy difference. Only the Hermitian branch
is used, for input and output states of the same fixed channel. -/
def integrand (R : J → Matrix E A ℂ) (M : Matrix A A ℂ) (s : ℝ) : ℝ := by
  classical
  exact if h : M.IsHermitian ∧ (send R M).IsHermitian then
    total (weights R h.1.eigenvectorUnitary h.2.eigenvectorUnitary)
      h.1.eigenvalues h.2.eigenvalues s else 0

end ParticleLoss.Variational
