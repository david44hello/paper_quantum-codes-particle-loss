/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Invariant.Model
public import ParticleLoss.Ordered.Model
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Polynomial realization of occupation coordinates

The weight of a monomial in the Fock inner product is the product of
the factorials of the exponents. Forms of one fixed degree are expanded
in the corresponding normalized monomials.
-/

@[expose] public section
noncomputable section

namespace ParticleLoss.Forms
open Finset Boson Center Invariant
open scoped ComplexConjugate
variable {q N : ℕ} {G : Type} [AddCommGroup G]

abbrev Poly (q : ℕ) := MvPolynomial (Fin q) ℂ

def factor (B : Occ q N) : ℂ :=
  (Real.sqrt (Ordered.multiplicity B.toMultiset : ℝ) : ℂ)

def polynomial (f : Form q N) : Poly q :=
  ∑ B, MvPolynomial.monomial B.toMultiset.toFinsupp (f B / factor B)

def coordinates (N : ℕ) (p : Poly q) : Form q N :=
  fun B => factor B * p.coeff B.toMultiset.toFinsupp

def pairing (N : ℕ) (p r : Poly q) : ℂ :=
  ∑ B : Occ q N, (Ordered.multiplicity B.toMultiset : ℂ) *
    conj (p.coeff B.toMultiset.toFinsupp) * r.coeff B.toMultiset.toFinsupp

def differential (p : Poly q) (u : Fin q → ℂ) : Poly q :=
  ∑ i, u i • MvPolynomial.pderiv i p

/-- Stability under all shifts and inverse phases of the dual action.
Every subspace is automatically stable under central scalars. -/
def Stable (e : Fin q ≃ G) (S : Submodule ℂ (Fin q → ℂ)) : Prop :=
  (∀ a x, x ∈ S → (fun i => x (move e (-a) i)) ∈ S) ∧
  (∀ (χ : AddChar G ℂ) x, x ∈ S → (fun i => χ (-(e i)) * x i) ∈ S)

end ParticleLoss.Forms
