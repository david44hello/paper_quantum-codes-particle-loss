/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Covariance.Model
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

/-! # Phases and permutations in the hard-core sector -/
@[expose] public section
noncomputable section

namespace ParticleLoss.HardCore
open Finset Matrix ParticleLoss.Bound ParticleLoss.Nested ParticleLoss.Entropy
open ParticleLoss.Input ParticleLoss.Covariance
open scoped ComplexOrder ComplexConjugate
variable {q n N t K : ℕ}

/-- Pull back a set of occupied labels by relabeling its elements. -/
def rename (σ : Equiv.Perm (Fin q)) (Y : Sector q n) : Sector q n :=
  ⟨Y.val.map σ.toEmbedding, (card_map _).trans Y.property⟩

def phase (z : Fin q → ℂ) (Y : Sector q n) := ∏ i ∈ Y.val, z i

def changeModes (z : Fin q → ℂ) (σ : Equiv.Perm (Fin q)) (n : ℕ) :
    Matrix (Sector q n) (Sector q n) ℂ :=
  Matrix.of fun Y Z => if Z = rename σ Y then phase z Z else 0

abbrev Bits (q : ℕ) := Fin q → Bool
abbrev Choice (q : ℕ) := Equiv.Perm (Fin q) × Bits q

def signs (b : Bits q) (i : Fin q) : ℂ := if b i then -1 else 1

def action (n : ℕ) (g : Choice q) := changeModes (signs g.2) g.1 n

def mean {L : Type} [Fintype L] (f : L → ℂ) : ℂ :=
  (Fintype.card L : ℂ)⁻¹ * ∑ l, f l

def average (M : Matrix (Sector q n) (Sector q n) ℂ) :=
  ∑ g : Choice q, (Fintype.card (Choice q) : ℝ)⁻¹ • act (action n g) M

end ParticleLoss.HardCore
