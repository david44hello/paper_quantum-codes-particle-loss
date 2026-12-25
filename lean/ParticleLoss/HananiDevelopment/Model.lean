/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ParticleLoss.Nineteen.Model
public import ParticleLoss.Starter.Model

/-! # Translation of almost parallel rows -/

@[expose] public section
noncomputable section

namespace ParticleLoss.HananiDevelopment
open Finset Families Hanani
variable {A C I : Type} [AddCommGroup A] [Fintype A] [Fintype C] [Fintype I]

abbrev Point (C A : Type) := Option (C × A)
abbrev Label (I A : Type) := Option (I × A)

def shift (k : A) : Point C A ≃ Point C A :=
  Equiv.optionCongr (Equiv.prodCongr (Equiv.refl C) (Equiv.addRight k))

def row (f : I → Point C A → ℕ) (r : Point C A → ℕ) : Label I A → Point C A → ℕ
  | none => r
  | some (i,k) => fun p => f i (shift k p)

def together (u : Point C A → ℕ) (p q : Point C A) : Prop :=
  u p ≠ 0 ∧ u p = u q

def triples (u : Point C A → ℕ) : Prop :=
  ∀ p, u p ≠ 0 → (univ.filter fun q => u q = u p).card = 3

/-- Color zero marks omitted points. Every starter develops into |A|
ordinary rows. Only the single residual partition is translation invariant. -/
structure Valid (f : I → Point C A → ℕ) (r : Point C A → ℕ) : Prop where
  count : Fintype.card C = 2 * Fintype.card I
  sizes : ∀ i, triples (f i)
  residual : triples r
  hole : ∀ i, ∃! p, f i p = 0
  free : r none = 0
  invariant : ∀ b c (x y : A), together r (some (b,x)) (some (c,y)) ↔
    together r (some (b,0)) (some (c,y-x))
  infinity : ∀ b, ∃! j, together (row f r j) none (some (b,0))
  diff : ∀ b c (d : A), b ≠ c ∨ d ≠ 0 →
    ∃! j, together (row f r j) (some (b,0)) (some (c,d))

end ParticleLoss.HananiDevelopment
