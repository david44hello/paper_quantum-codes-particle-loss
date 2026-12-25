/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Compression.Model

/-! # The degree-one coefficient and its two algebraic bounds -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Okada
open Finset ParticleLoss.Boson ParticleLoss.Compression
open scoped ComplexConjugate
variable {q N K n m : ℕ}

def dimSym (q n : ℕ) := (q+n-1).choose n

/-- The explicit degree-one expression in the paper. -/
def W₁ (q N j : ℕ) : ℝ :=
  ((q:ℝ)+1) * (q * ((N:ℝ)-j) * (N+(j:ℝ)+q-1) - (N:ℝ)^2) /
    ((dimSym q N:ℝ) * N * (N+(q:ℝ)))

/-- The two numerical branches of Okada, Lemma 3.5.1, evaluated
at the displayed coefficient. These definitions assume no bound. -/
def first (q N : ℕ) : ℝ :=
  -W₁ q N N * dimSym q N / (W₁ q N 0 - W₁ q N N)

def second (q N : ℕ) : ℝ :=
  1 / (W₁ q N 1 - W₁ q N N)

def TracelessOrthogonal (W : Fin K → Occ q N → ℂ) : Prop :=
  ∀ H : Occ q 1 → Occ q 1 → ℂ, (∑ i, H i i) = 0 →
    (∑ k, compression N (splitLoss q N 1) W H k k) = 0

end ParticleLoss.Okada
