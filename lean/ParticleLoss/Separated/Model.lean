/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Balance.Model
public import ParticleLoss.Nested.Model
public import Mathlib.Algebra.Order.Floor.Div

/-! # Arbitrary separated families of binary occupations

A label is an occupied set, with no partition into design classes.
Each logical word is the square root of a probability distribution on
the given family, extended by zero.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.Separated
open Finset Nested Balance
open scoped ComplexConjugate
variable {q N t K : ℕ} {F : Finset (Sector q N)}

def Packing (F : Finset (Sector q N)) (t : ℕ) : Prop :=
  ∀ B ∈ F, ∀ C ∈ F, B ≠ C → (B.val ∩ C.val).card < N-t

def Supported (F : Finset (Sector q N)) (v : Sector q N → ℂ) : Prop :=
  ∀ B, B ∉ F → v B = 0

def prob (F : Finset (Sector q N)) (t : ℕ) (B : F) (T : Sector q t) : ℝ :=
  if T.val ⊆ B.val.val then (N.choose t : ℝ)⁻¹ else 0

def encoder (F : Finset (Sector q N)) (μ : Fin K → F → ℝ) (k : Fin K) (B : Sector q N) : ℂ :=
  if h : B ∈ F then (Real.sqrt (μ k ⟨B,h⟩) : ℂ) else 0

end ParticleLoss.Separated
