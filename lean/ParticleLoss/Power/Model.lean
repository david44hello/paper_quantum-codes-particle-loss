/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Covariance.Model
public import ParticleLoss.Raw.Coordinates
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Mode changes on ordered tensor powers and invariant sectors -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Power
open Finset Matrix ParticleLoss.Raw ParticleLoss.Tensor ParticleLoss.Covariance
open scoped ComplexConjugate ComplexOrder
variable {q n m t : ℕ} {I A E : Type} [Fintype I] [Fintype A] [Fintype E]
variable [DecidableEq I] [DecidableEq A] [DecidableEq E]
variable {X : Matrix (Fin q) (Fin q) ℂ}

abbrev Modes (q : ℕ) := Matrix (Fin q) (Fin q) ℂ

def tensor (X : Modes q) (n : ℕ) : Matrix (Tuple q n) (Tuple q n) ℂ :=
  Matrix.of fun Y Z => ∏ i, X (Y i) (Z i)

def embed (T : Expansion q I) (n : ℕ) : Matrix (Tuple q n) I ℂ :=
  Matrix.of fun Y a => entry T Y a

def sector (T : Expansion q I) (n : ℕ) (X : Modes q) : Matrix I I ℂ :=
  (embed T n)ᴴ * tensor X n * embed T n

/-- The ordered mode action maps the image of the embedding into itself. -/
def Stable (T : Expansion q I) (n : ℕ) (X : Modes q) : Prop :=
  ∀ v, ∃ w, ∀ Y : Tuple q n,
    (tensor X n *ᵥ (fun Z => T v (List.ofFn Z))) Y = T w (List.ofFn Y)

def Realizes (T : Expansion q I) (n : ℕ) (X : Modes q) : Prop :=
  embed T n * sector T n X = tensor X n * embed T n

def Groups (T : Expansion q I) (L : Expansion q A) (R : Expansion q E)
    (n m t : ℕ) (V : Split I A E) : Prop :=
  m+t = n ∧ ∀ v (Y : Tuple q m) (Z : Tuple q t),
    T v (List.ofFn Y ++ List.ofFn Z) = grouped L R (V v) Y Z

end ParticleLoss.Power
