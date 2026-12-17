/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Center.Model
public import ParticleLoss.Families.Model
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Invariant forms in the normalized monomial basis

Translations permute the mode labels. A character acts on a monomial
by its value on the sum of the labels. On the dual input the phase
is inverse. A scalar of order dividing N acts on the derivative output
by its (N−1)-st power, which is also its inverse.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.Invariant
open Finset Boson Center Equality
open scoped ComplexConjugate
variable {q N K : ℕ} {G : Type} [AddCommGroup G]

abbrev Form (q N : ℕ) := Occ q N → ℂ
abbrev Table (q N : ℕ) := Fin q → Occ q (N-1) → ℂ

def Fixed (e : Fin q ≃ G) (f : Form q N) : Prop :=
  (∀ a B, f (shift e a B) = f B) ∧
  (∀ (χ : AddChar G ℂ) B, χ (charge e B) * f B = f B) ∧
  ∀ z : ℂ, z^N = 1 → ∀ B, z^N * f B = f B

def Intertwines (e : Fin q ≃ G) (N : ℕ) (U : Table q N) : Prop :=
  (∀ a i Y, U (move e a i) (shift e a Y) = U i Y) ∧
  (∀ (χ : AddChar G ℂ) i Y, χ (charge e Y) * U i Y = χ (-(e i)) * U i Y) ∧
  ∀ z : ℂ, z^N = 1 → ∀ i Y, z^(N-1) * U i Y = z⁻¹ * U i Y

/-- In normalized monomials the j-th partial derivative is a mode
annihilation. Here the index j comes first. -/
def deriv (f : Form q N) : Table q N := annihilate f

def Pattern (e : Fin q ≃ G) (N : ℕ) (u : Rows e N → ℂ) (U : Table q N) : Prop :=
  ∀ Z : Rows e N, ∀ i j, U j (label e N (Z,i)) = if i = j then u Z else 0

end ParticleLoss.Invariant
