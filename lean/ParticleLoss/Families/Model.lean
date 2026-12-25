/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Equality.Model
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Triple and augmented quadruple systems -/
@[expose] public section
noncomputable section

namespace ParticleLoss.Families
open Finset ParticleLoss.Boson ParticleLoss.Equality
open scoped ComplexConjugate
variable {q N K L : ℕ}

/-- A class may be empty. A block is a set of modes. -/
abbrev Blocks (q K : ℕ) := Fin K → Finset (Fin q) → Prop

def Packing (D : Blocks q K) : Prop :=
  ∀ k B C, D k B → D k C → ∀ i, i ∈ B → i ∈ C → B = C

def Full (D : Blocks q K) : Prop :=
  ∀ k i, ∃ B, D k B ∧ i ∈ B

/-- Each t-set occurs in a unique labelled block of size b. -/
def Steiner (D : Blocks q K) (b t : ℕ) : Prop :=
  ∀ A : Finset (Fin q), A.card = t →
    ∃! p : Fin K × Finset (Fin q), D p.1 p.2 ∧ p.2.card = b ∧ A ⊆ p.2

structure Uniform (D : Blocks q K) (b t : ℕ) : Prop where
  size : ∀ k B, D k B → B.card = b
  packing : Packing D
  steiner : Steiner D b t

structure Augmented (D : Blocks q K) : Prop where
  size : ∀ k B, D k B → B.card = 4 ∨ B.card = 2
  packing : Packing D
  full : Full D
  quads : Steiner D 4 3
  pairs : Steiner D 2 2

def Through (D : Blocks q K) (b : ℕ) (i : Fin q) (k : Fin K) : Prop :=
  ∃ B, D k B ∧ B.card = b ∧ i ∈ B

open scoped Classical in
def degree (D : Blocks q K) (b : ℕ) (i : Fin q) : ℕ :=
  (univ.filter (Through D b i)).card

/-- The new class at zero is empty. -/
def extend (D : Blocks q K) : Blocks q (K+1) :=
  fun k B => ∃ a : Fin K, a.succ = k ∧ D a B

/-- Concatenate a quadruple resolution and a one-factorization. -/
def merge (D : Blocks q K) (M : Blocks q L) : Blocks q (K+L) :=
  fun k => Sum.elim D M (finSumFinEquiv.symm k)

abbrev Supports (q K : ℕ) := Fin K → Multiset (Fin q) → Prop

/-- A triple or a tripled mode missed by the class. -/
def cubic (D : Blocks q K) : Supports q K := fun k X =>
  (∃ B, D k B ∧ X = B.val) ∨
  ∃ i, ¬ Through D 3 i k ∧ X = Multiset.replicate 3 i

/-- A square-free quadruple or a doubled pair. Class zero is the extra word. -/
def quartic (D : Blocks q K) : Supports q (K+1) := fun k X =>
  (k = 0 ∧ ∃ i, X = Multiset.replicate 4 i) ∨
  ∃ a : Fin K, a.succ = k ∧ ∃ B, D a B ∧
    X = if B.card = 4 then B.val else B.val + B.val

open scoped Classical in
/-- The coefficient is the square root of the fraction of modes covered
by this term. The occupation multiplicities are supplied by the support. -/
def word (N : ℕ) (P : Supports q K) (k : Fin K) (B : Occ q N) : ℂ :=
  if P k B.toMultiset then (Real.sqrt (B.toMultiset.toFinset.card : ℝ) : ℂ) * scale q else 0

def decoder (N : ℕ) (e : Fin K × Occ q 1 ≃ Occ q (N-1)) :
    Recovery K (Occ q (N-1)) (Occ q 1) :=
  fun T k Y => if Y = e (k,T) then 1 else 0

/-- Full claim for a specified support, including the inverse labelling
decoder and its action on the actual occupation split. -/
def Attains (N : ℕ) (P : Supports q K) : Prop :=
  Nonnegative (word N P) ∧ Corrects (splitLoss q N 1) (word N P) ∧
  K*q = (q+N-2).choose (N-1) ∧
  ∃ e : Fin K × Occ q 1 ≃ Occ q (N-1),
    (∀ k Y T, splitLoss q N 1 (word N P k) Y T = if Y = e (k,T) then scale q else 0) ∧
    Recovers (splitLoss q N 1) (word N P) (decoder N e)

end ParticleLoss.Families
