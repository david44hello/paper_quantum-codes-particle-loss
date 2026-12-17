/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Tensor.Model
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn

/-! # Partial traces in the ordered tensor basis

A tuple enumerates all labels in order, including repeated labels.
A permutation specifies which positions receive the retained and erased
tuples. Both sides of a matrix entry use the same permutation.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.Raw
open Finset Nested Tensor Damping
open scoped ComplexConjugate
variable {q N t m : ℕ} {A I E : Type}

abbrev Tuple (q n : ℕ) := Fin n → Fin q
abbrev Expansion (q : ℕ) (A : Type) := (A → ℂ) → StringOf q → ℂ

def place (σ : Equiv.Perm (Fin (m+t))) (Y : Tuple q m) (L : Tuple q t) : StringOf q :=
  List.ofFn (Fin.append Y L ∘ σ)

/-- Sum the common lost string over its full ordered tensor basis. -/
def survivors (σ : Equiv.Perm (Fin (m+t))) (x y : StringOf q → ℂ) (Y Z : Tuple q m) : ℂ :=
  ∑ L : Tuple q t, x (place σ Y L) * conj (y (place σ Z L))

/-- Trace out the first group instead, keeping the environment. -/
def lost (σ : Equiv.Perm (Fin (m+t))) (x y : StringOf q → ℂ) (L R : Tuple q t) : ℂ :=
  ∑ Y : Tuple q m, x (place σ Y L) * conj (y (place σ Y R))

def entry [DecidableEq A] (T : Expansion q A) (Y : Tuple q m) (a : A) : ℂ :=
  T (fun b => if b = a then 1 else 0) (List.ofFn Y)

/-- The matrix T ρ T† in the ordered basis. -/
def expand [Fintype A] [DecidableEq A] (T : Expansion q A) (ρ : A → A → ℂ)
    (Y Z : Tuple q m) : ℂ :=
  ∑ a, ∑ b, (entry T Y a * conj (entry T Z b)) * ρ a b

end ParticleLoss.Raw
