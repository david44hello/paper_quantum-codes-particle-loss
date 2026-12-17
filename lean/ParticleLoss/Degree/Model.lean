/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Layers.Model
public import Mathlib.LinearAlgebra.Span.Basic

/-! # Operator degree on symmetric powers -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Degree
open Finset Matrix ParticleLoss.Boson ParticleLoss.Okada ParticleLoss.Ladder ParticleLoss.Layers
open scoped ComplexConjugate
variable {q N n K j : ℕ}

/-- Span the identity and products of at most j one-body generators. -/
def degree (q n : ℕ) : ℕ → Submodule ℂ (Endo q n)
  | 0 => Submodule.span ℂ {1}
  | j+1 => Submodule.span ℂ {X | X ∈ degree q n j ∨
      ∃ (i k : Fin q) (Y : Endo q n), Y ∈ degree q n j ∧ X = gen n i k * Y}

/-- Insert the two indicated indices. -/
def insertPair (i k : Fin q) (X : Endo q n) : Endo q (n+1) :=
  (ann n i)ᴴ * X * ann n k

/-- Lift from degree j to particle count n. Only j ≤ n is used. -/
def extend (q j : ℕ) : (n : ℕ) → Endo q j →ₗ[ℂ] Endo q n
  | 0 => if h : j = 0 then (by subst j; exact LinearMap.id) else 0
  | n+1 => if h : j = n+1 then (by subst j; exact LinearMap.id)
      else (raiseBoth q n).comp (extend q j n)

end ParticleLoss.Degree
